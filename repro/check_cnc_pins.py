#!/usr/bin/env python3
"""Regression negative control for the cube-and-conquer (CnC) manifest pins.

Author: Keven Crick (ORCID: 0009-0005-1705-5205)
Pure Python 3 standard library. Zero network access. Does not modify the kit or DIR.

Usage (from the root of this verification kit, after extracting both release assets
into one directory DIR):

    python3 -IB repro/check_cnc_pins.py --artifacts-dir DIR

Checks, all fail-closed (exit 1 on any defect):
  A. repro/ARTIFACTS_MANIFEST.json `archived_bundles` lists exactly the files present in
     each bundle subdirectory of DIR, with matching SHA-256 digests.
  B. Positive control: repro/verify_all.py --artifacts-dir DIR (manifest/SHA mode; no
     cake_lpr, no Lean) on the unmodified kit exits 0 with verdict
     "PASS_WITNESS_AND_MANIFEST_SHA_ONLY" and 3/3 CnC manifests attested.
  C. Negative controls: for each of the 3 CnC manifest pins in MANIFEST.json, a temporary
     kit copy with (i) a wrong manifest file name or (ii) a wrong manifest SHA-256 must make
     repro/verify_all.py exit 1 with verdict "FAIL" and a failure naming that entry.
Emits verdict "PASS_CNC_PIN_CONTROLS" or "FAIL".
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Tuple


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def cnc_pins(manifest: Dict[str, Any]) -> List[Tuple[str, Dict[str, Any], str, str]]:
    """Return (label, entry, file_key, sha_key) for every CnC manifest pin."""
    pins = []
    for e in manifest["exact_values"]:
        if "cube_manifest_file" in e:
            pins.append((e["id"], e, "cube_manifest_file", "cube_manifest_sha256"))
    rig = manifest.get("certified_rigidity")
    if rig and "case_manifest_file" in rig:
        pins.append(("n109_rigidity", rig, "case_manifest_file", "case_manifest_sha256"))
    return pins


def run_verify(verifier: Path, kit_dir: Path, art: Path, out_dir: Path, tag: str) -> Tuple[int, Dict[str, Any]]:
    out_p = out_dir / f"{tag}.stdout.json"
    err_p = out_dir / f"{tag}.stderr.txt"
    with out_p.open("wb") as fo, err_p.open("wb") as fe:
        rc = subprocess.run(
            [sys.executable, "-I", "-B", str(verifier), "--kit-dir", str(kit_dir), "--artifacts-dir", str(art)],
            stdout=fo, stderr=fe, timeout=300, check=False,
        ).returncode
    try:
        rep = json.loads(out_p.read_text(encoding="utf-8"))
    except (ValueError, OSError):
        rep = {}
    return rc, rep


def main() -> int:
    kit = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="CnC manifest pin positive/negative controls.")
    ap.add_argument("--artifacts-dir", required=True, help="Directory with both release assets extracted")
    args = ap.parse_args()
    art = Path(args.artifacts_dir).resolve()
    failures: List[str] = []
    report: Dict[str, Any] = {"schema": "erdos176.check_cnc_pins_report.v1.2.2", "artifacts_manifest": {}, "positive_control": {}, "negative_controls": []}
    if not art.is_dir():
        print(json.dumps({"verdict": "FAIL", "failures": [f"--artifacts-dir not a directory: {args.artifacts_dir!r}"]}, indent=2))
        return 1

    # A. ARTIFACTS_MANIFEST archived_bundles == files present in DIR (names + SHA-256)
    am = json.loads((kit / "repro" / "ARTIFACTS_MANIFEST.json").read_text(encoding="utf-8"))
    n_files = 0
    for sub, files in sorted(am["archived_bundles"].items()):
        d = art / sub
        present = sorted(p.name for p in d.iterdir() if p.is_file()) if d.is_dir() else []
        if present != sorted(files):
            failures.append(f"ARTIFACTS_MANIFEST {sub}: listed {sorted(files)} != present {present}")
            continue
        for name, exp in sorted(files.items()):
            n_files += 1
            if sha256_file(d / name) != exp:
                failures.append(f"ARTIFACTS_MANIFEST {sub}/{name}: SHA-256 mismatch")
    report["artifacts_manifest"] = {"bundles": len(am["archived_bundles"]), "files_checked": n_files}

    manifest = json.loads((kit / "MANIFEST.json").read_text(encoding="utf-8"))
    pins = cnc_pins(manifest)
    if len(pins) != 3:
        failures.append(f"expected 3 CnC manifest pins, found {len(pins)}")
    verifier = kit / "repro" / "verify_all.py"

    with tempfile.TemporaryDirectory(prefix="cnc_pins_") as td:
        tdp = Path(td)
        logs = tdp / "logs"
        logs.mkdir()

        # B. Positive control on the unmodified kit
        rc, rep = run_verify(verifier, kit, art, logs, "positive")
        pos_ok = (rc == 0 and rep.get("verdict") == "PASS_WITNESS_AND_MANIFEST_SHA_ONLY"
                  and rep.get("cnc_manifests_attested") == 3 and rep.get("cnc_manifests_expected") == 3
                  and rep.get("failures") == [])
        report["positive_control"] = {"exit_code": rc, "verdict": rep.get("verdict"),
                                      "cnc_manifests_attested": rep.get("cnc_manifests_attested"), "ok": pos_ok}
        if not pos_ok:
            failures.append(f"positive control failed: rc={rc} verdict={rep.get('verdict')} failures={rep.get('failures')}")

        # C. Negative controls on temporary kit copies (one corrupted pin each)
        for i, (label, _entry, fkey, skey) in enumerate(pins):
            for kind in ("wrong_name", "wrong_sha256"):
                mk = tdp / f"kit_{i}_{kind}"
                shutil.copytree(kit / "repro", mk / "repro", ignore=shutil.ignore_patterns("__pycache__"))
                m2 = copy.deepcopy(manifest)
                tgt = [p for p in cnc_pins(m2) if p[0] == label][0][1]
                if kind == "wrong_name":
                    stem = tgt[fkey].rsplit("_", 1)[0]
                    tgt[fkey] = stem + "_manifest.json"
                else:
                    s = tgt[skey]
                    tgt[skey] = s[:-1] + ("0" if s[-1] != "0" else "1")
                (mk / "MANIFEST.json").write_text(json.dumps(m2, indent=2, sort_keys=True) + "\n", encoding="utf-8")
                rc, rep = run_verify(verifier, mk, art, logs, f"neg_{i}_{kind}")
                fl = rep.get("failures") or []
                named = any(f.startswith(label) for f in fl)
                rejected = (rc == 1 and rep.get("verdict") == "FAIL" and named)
                if kind == "wrong_name":
                    rejected = rejected and rep.get("cnc_manifests_attested") == 2
                report["negative_controls"].append({"pin": label, "mutation": kind, "exit_code": rc,
                                                    "verdict": rep.get("verdict"),
                                                    "cnc_manifests_attested": rep.get("cnc_manifests_attested"),
                                                    "rejected": rejected})
                if not rejected:
                    failures.append(f"negative control not rejected: {label} {kind} rc={rc} verdict={rep.get('verdict')}")

    n_neg = len(report["negative_controls"])
    report["negative_controls_rejected"] = sum(1 for r in report["negative_controls"] if r["rejected"])
    report["negative_controls_expected"] = n_neg
    if n_neg != 6:
        failures.append(f"expected 6 negative controls, ran {n_neg}")
    report["failures"] = failures
    report["verdict"] = "FAIL" if failures else "PASS_CNC_PIN_CONTROLS"
    print(json.dumps(report, indent=2))
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
