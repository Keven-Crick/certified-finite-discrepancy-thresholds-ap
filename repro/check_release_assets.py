#!/usr/bin/env python3
"""Release-asset member audit: tarball member paths vs the repro/verify_all.py pins.

Author: Keven Crick (ORCID: 0009-0005-1705-5205)
Pure Python 3 standard library (optionally cross-checks `tar -tvf` if a `tar` binary is on PATH).
Zero network access. Reads the compressed release assets; extracts nothing; modifies nothing.

Usage (from the root of this verification kit; DIR holds the two downloaded .tar.xz assets):

    python3 -IB repro/check_release_assets.py --assets-dir DIR

Checks, all fail-closed (exit 1 on any defect):
  A. Each asset's SHA-256 and size equal the pins in repro/ARTIFACTS_MANIFEST.json, and the
     `release_assets` block of MANIFEST.json agrees with it (file, SHA-256, size, coverage, hosting).
  B. Every member is a regular file or directory with a relative path (no links, devices, absolute
     paths, or `..`), and lies under a bundle subdirectory the asset covers.
  C. The member file paths of each asset equal exactly the set of paths that repro/verify_all.py
     pins in MANIFEST.json for the covered subdirectories (direct CNF/LRAT pairs, CnC base CNFs and
     CnC manifests), and each member's SHA-256 (streamed from the archive) equals its pin and its
     entry in repro/ARTIFACTS_MANIFEST.json `archived_bundles`.
  D. If `tar` is available, the member paths listed by `tar -tvf ASSET` equal those read by tarfile.
Emits verdict "PASS_RELEASE_ASSET_MEMBERS" or "FAIL".
"""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path, PurePosixPath
from typing import Any, Dict, List


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_all_pins(manifest: Dict[str, Any]) -> Dict[str, str]:
    """Map 'subdir/file' -> sha256 for every artifact path repro/verify_all.py opens under --artifacts-dir."""
    pins: Dict[str, str] = {}
    for e in manifest["exact_values"]:
        sub = e["archive_subdir"]
        for enc in e.get("unsat_certificates", {}).values():
            pins[f"{sub}/{enc['cnf_file']}"] = enc["cnf_sha256"]
            pins[f"{sub}/{enc['lrat_file']}"] = enc["lrat_sha256"]
        if "cube_manifest_file" in e:
            pins[f"{sub}/{e['base_cnf_file']}"] = e["base_cnf_sha256"]
            pins[f"{sub}/{e['cube_manifest_file']}"] = e["cube_manifest_sha256"]
    rig = manifest.get("certified_rigidity")
    if rig:
        sub = rig["archive_subdir"]
        pins[f"{sub}/{rig['base_cnf_file']}"] = rig["base_cnf_sha256"]
        pins[f"{sub}/{rig['case_manifest_file']}"] = rig["case_manifest_sha256"]
    return pins


def tar_cli_paths(asset: Path, out_dir: Path) -> Dict[str, Any]:
    tar_bin = shutil.which("tar")
    if not tar_bin:
        return {"available": False}
    out_p = out_dir / (asset.name + ".tvf.txt")
    err_p = out_dir / (asset.name + ".tvf.err")
    with out_p.open("wb") as fo, err_p.open("wb") as fe:
        rc = subprocess.run([tar_bin, "-tvf", str(asset)], stdout=fo, stderr=fe, timeout=120, check=False).returncode
    lines = [ln for ln in out_p.read_text(encoding="utf-8", errors="replace").splitlines() if ln.strip()]
    # GNU/bsdtar long listing: the member path is the last whitespace-separated field (no spaces in our names)
    paths = sorted(ln.split()[-1].rstrip("/") for ln in lines if not ln.startswith("d"))
    return {"available": True, "exit_code": rc, "file_paths": paths,
            "listing_sha256": hashlib.sha256(out_p.read_bytes()).hexdigest(), "listing_lines": len(lines)}


def main() -> int:
    kit = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Audit release-asset member paths against the verify_all.py pins.")
    ap.add_argument("--assets-dir", required=True, help="Directory holding the downloaded .tar.xz release assets")
    args = ap.parse_args()
    adir = Path(args.assets_dir).resolve()
    failures: List[str] = []
    manifest = json.loads((kit / "MANIFEST.json").read_text(encoding="utf-8"))
    am = json.loads((kit / "repro" / "ARTIFACTS_MANIFEST.json").read_text(encoding="utf-8"))
    pins = verify_all_pins(manifest)
    bundles = am["archived_bundles"]
    report: Dict[str, Any] = {"schema": "erdos176.check_release_assets_report.v1.2.2", "assets": [],
                              "verify_all_pins": len(pins)}

    # A. pins and MANIFEST.json / ARTIFACTS_MANIFEST.json agreement
    if manifest.get("release_assets") != am["compressed_release_assets"]:
        failures.append("MANIFEST.json release_assets != repro/ARTIFACTS_MANIFEST.json compressed_release_assets")
    covered_paths: set = set()
    with tempfile.TemporaryDirectory(prefix="relassets_") as td:
        for a in am["compressed_release_assets"]:
            p = adir / a["file"]
            rec: Dict[str, Any] = {"file": a["file"], "hosted_at": [h["service"] for h in a.get("hosted_at", [])]}
            report["assets"].append(rec)
            if not p.is_file():
                failures.append(f"{a['file']}: missing in --assets-dir")
                continue
            rec["sha256"] = sha256_file(p)
            rec["size_bytes"] = p.stat().st_size
            if rec["sha256"] != a["sha256"] or rec["size_bytes"] != a["size_bytes"]:
                failures.append(f"{a['file']}: SHA-256/size mismatch vs ARTIFACTS_MANIFEST")
                continue
            covers = set(a["covers"])
            exp_paths = {k: v for k, v in pins.items() if k.split("/", 1)[0] in covers}
            for sub in covers:
                for fn, h in bundles.get(sub, {}).items():
                    if pins.get(f"{sub}/{fn}") != h:
                        failures.append(f"{a['file']}: archived_bundles {sub}/{fn} not equal to a verify_all pin")
            # B + C. members via tarfile (streamed, nothing extracted)
            members: Dict[str, str] = {}
            with tarfile.open(p, "r:*") as tf:
                for m in tf:
                    pp = PurePosixPath(m.name)
                    if pp.is_absolute() or ".." in pp.parts or not (m.isfile() or m.isdir()):
                        failures.append(f"{a['file']}: unsafe member {m.name!r} (type {m.type!r})")
                        continue
                    if m.isdir():
                        continue
                    if pp.parts[0] not in covers or len(pp.parts) != 2:
                        failures.append(f"{a['file']}: member outside covered bundle dirs: {m.name}")
                    f = tf.extractfile(m)
                    h = hashlib.sha256()
                    for chunk in iter(lambda: f.read(1 << 20), b""):
                        h.update(chunk)
                    members[str(pp)] = h.hexdigest()
            rec["members"] = len(members)
            rec["member_paths"] = sorted(members)
            missing = sorted(set(exp_paths) - set(members))
            unpinned = sorted(set(members) - set(exp_paths))
            bad_sha = sorted(k for k in set(members) & set(exp_paths) if members[k] != exp_paths[k])
            if missing:
                failures.append(f"{a['file']}: verify_all pins with no member: {missing}")
            if unpinned:
                failures.append(f"{a['file']}: members not pinned by verify_all: {unpinned}")
            if bad_sha:
                failures.append(f"{a['file']}: member SHA-256 != pin: {bad_sha}")
            rec["pins_matched"] = len(set(members) & set(exp_paths)) - len(bad_sha)
            covered_paths |= set(members)
            # D. tar -tvf cross-check
            cli = tar_cli_paths(p, Path(td))
            rec["tar_tvf"] = {k: v for k, v in cli.items() if k != "file_paths"}
            if cli.get("available"):
                if cli["exit_code"] != 0 or cli["file_paths"] != sorted(members):
                    failures.append(f"{a['file']}: tar -tvf member paths differ from tarfile listing")
    uncovered = sorted(set(pins) - covered_paths)
    if uncovered:
        failures.append(f"verify_all pins not shipped in any release asset: {uncovered}")
    report["verify_all_pins_shipped"] = len(set(pins) & covered_paths)
    report["failures"] = failures
    report["verdict"] = "FAIL" if failures else "PASS_RELEASE_ASSET_MEMBERS"
    print(json.dumps(report, indent=2))
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
