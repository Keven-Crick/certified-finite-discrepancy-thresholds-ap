#!/usr/bin/env python3
"""Standalone Verification Suite for Certified Finite Discrepancy Thresholds and Lower-Bound Witnesses (v1.2.1).

Author: Keven Crick (ORCID: 0009-0005-1705-5205)
Pure Python 3 standard library. Zero network access. Zero third-party packages. Zero subprocess.PIPE.

Explicit, Fail-Closed Verdict Hierarchy:
  - Default zero-argument mode (`python3 -IB repro/verify_all.py`, < 0.5 s):
      Verifies all 16 witnesses + n=108 non-template control + 4,560-pair overlap bound +
      SHA-256 digests + Lean static/receipt audits. Emits verdict: "PASS_WITNESS_ONLY"
      (direct_lrat_replay_performed: false, cnc_lrat_replay_performed: false).
  - With `--artifacts-dir DIR` only (no `--cake-lpr`, no `--require-lrat`):
      Fails closed (exit 1) on any missing/empty/corrupted proof file or incomplete CnC manifest.
      Checks all 24 single-file CNF/LRAT SHA-256s AND distinct-ID exact 0..N-1 coverage of all 3
      CnC manifests (n10_4_exact 0..255, n7_5_exact 0..4159, n109_rigidity 0..2079).
      Emits verdict: "PASS_WITNESS_AND_MANIFEST_SHA_ONLY".
  - With `--artifacts-dir DIR --cake-lpr PATH` (or `--require-lrat`):
      Fails closed (exit 1) on any missing/empty/corrupted proof, incomplete/duplicate/SAT/failed
      CnC manifest entry, or cake_lpr failure. Replays all 12 direct dual-encoding CNF+LRAT pairs
      via cake_lpr (`s VERIFIED UNSAT`) and audits exact 0..N-1 coverage of all 3 CnC manifests
      (whose 10.96 GB raw LRAT streams are not shipped).
      Emits verdict: "PASS_DIRECT_REPLAY_AND_CNC_MANIFEST_ATTESTED"
      (direct_lrat_replay_performed: true, cnc_manifest_attested_only: true, cnc_lrat_replay_performed: false).
  - Optional `--lean PATH`:
      Live-compiles Erdos176CertKit.lean (33 thms) + N75OrbitCert.lean (3 thms) + N109SymmCert.lean
      (3 thms) = 39 theorems (~6 s) under `lean -j 1 -M 1536`, checking standard axioms only.
      Add `--lean-all` to also compile LowerBoundCerts.lean (10 thms, ~100 s) = all 4/4 modules (49 thms).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
FORBIDDEN_LEAN_PATTERNS = (
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("axiom", r"^\s*axiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("ofReduceBool", r"\bofReduceBool\b"),
    ("trustCompiler", r"\btrustCompiler\b"),
    ("unsafe", r"\bunsafe\b"),
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_signs(raw: str) -> List[int]:
    s = raw.strip()
    if not s or any(ch not in "+-" for ch in s):
        raise ValueError("Witness must be a non-empty string over {'+', '-'}")
    return [0] + [1 if ch == "+" else -1 for ch in s]


def is_squarefree(n: int) -> bool:
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return False
        p += 1 if p == 2 else 2
    return True


def verify_erdos176(a: List[int], k: int, ell: int) -> Tuple[bool, int, int]:
    N = len(a) - 1
    worst = 0
    checked = 0
    max_d = (N - 1) // (k - 1) if k > 1 else 0
    for d in range(1, max_d + 1):
        for start in range(1, N - (k - 1) * d + 1):
            tot = 0
            pos = start
            for _ in range(k):
                tot += a[pos]
                pos += d
            checked += 1
            ab = -tot if tot < 0 else tot
            if ab > worst:
                worst = ab
    return (worst < ell), worst, checked


def verify_nonhom_ap(a: List[int], C: int) -> Tuple[bool, int]:
    N = len(a) - 1
    worst = 0
    for d in range(1, N + 1):
        for r in range(1, min(d, N) + 1):
            s = 0; lo = 0; hi = 0
            for n in range(r, N + 1, d):
                s += a[n]
                if s < lo: lo = s
                if s > hi: hi = s
                span = hi - lo
                if span > worst: worst = span
    return (worst <= C), worst


def verify_asymmetric(a: List[int], neg_bound: int, pos_bound: int) -> Tuple[bool, int, int]:
    N = len(a) - 1
    min_s = 0; max_s = 0; ok = True
    for d in range(1, N + 1):
        s = 0
        for n in range(d, N + 1, d):
            s += a[n]
            if s < min_s: min_s = s
            if s > max_s: max_s = s
            if s < -neg_bound or s > pos_bound:
                ok = False
    return ok, min_s, max_s


def verify_sqfree_cms(g: List[int], f_expected: str, C: int) -> Tuple[bool, bool, bool, int]:
    N = len(g) - 1
    cm_ok = (g[1] == 1)
    if cm_ok:
        for i in range(2, N + 1):
            if not cm_ok: break
            for j in range(2, N // i + 1):
                if g[i * j] != g[i] * g[j]:
                    cm_ok = False; break
    f_vals = [0] * (N + 1)
    f_chars = []
    for n in range(1, N + 1):
        if is_squarefree(n):
            f_vals[n] = g[n]
            f_chars.append("+" if g[n] == 1 else "-")
        else:
            f_vals[n] = 0
            f_chars.append("0")
    f_match = ("".join(f_chars) == f_expected.strip())
    worst = 0
    for d in range(1, N + 1):
        s = 0
        for n in range(d, N + 1, d):
            s += f_vals[n]
            ab = -s if s < 0 else s
            if ab > worst: worst = ab
    return (cm_ok and f_match and worst <= C), cm_ok, f_match, worst


def verify_cnc_manifest_items(
    items: Any, id_key: str, exp_n: int, label: str, failures: List[str]
) -> Dict[str, Any]:
    """Fail-closed distinct-ID, exact 0..exp_n-1 coverage, zero-SAT, and 100% cake_lpr verdict audit."""
    if not isinstance(items, list):
        failures.append(f"{label}: manifest items not a list")
        return {"attested_ok": False, "distinct_ids": 0, "expected_ids": exp_n}
    seen: Set[int] = set()
    dup_ids: List[int] = []
    sat_cnt = 0
    bad_verdict_cnt = 0
    bad_sha_cnt = 0
    for idx, row in enumerate(items):
        if not isinstance(row, dict):
            failures.append(f"{label}[{idx}]: non-dict row")
            continue
        raw_id = row.get(id_key)
        if not isinstance(raw_id, int) or isinstance(raw_id, bool):
            failures.append(f"{label}[{idx}]: missing/non-int {id_key}")
            continue
        if raw_id in seen:
            dup_ids.append(raw_id)
        seen.add(raw_id)
        st = row.get("status")
        if st is not None and st != "UNSAT":
            if st == "SAT":
                sat_cnt += 1
            bad_verdict_cnt += 1
        if row.get("cake_lpr_verdict") != "s VERIFIED UNSAT":
            bad_verdict_cnt += 1
        if not HEX64_RE.match(str(row.get("cnf_sha256", ""))) or not HEX64_RE.match(str(row.get("lrat_sha256", ""))):
            bad_sha_cnt += 1
        if not isinstance(row.get("lrat_bytes"), int) or row["lrat_bytes"] <= 0:
            bad_sha_cnt += 1
    expected_set = set(range(exp_n))
    missing = sorted(expected_set - seen)
    extra = sorted(seen - expected_set)
    if len(items) != exp_n:
        failures.append(f"{label}: item count {len(items)} != {exp_n}")
    if dup_ids:
        failures.append(f"{label}: duplicate {id_key}s ({len(dup_ids)}, first={dup_ids[:5]})")
    if missing:
        failures.append(f"{label}: missing {len(missing)} {id_key}s (first={missing[:5]})")
    if extra:
        failures.append(f"{label}: out-of-range {len(extra)} {id_key}s (first={extra[:5]})")
    if sat_cnt > 0:
        failures.append(f"{label}: {sat_cnt} SAT row(s) present")
    if bad_verdict_cnt > 0:
        failures.append(f"{label}: {bad_verdict_cnt} row(s) failed cake_lpr verdict check")
    if bad_sha_cnt > 0:
        failures.append(f"{label}: {bad_sha_cnt} row(s) missing valid cnf/lrat sha256 or positive lrat_bytes")
    ok = (len(items) == exp_n and not dup_ids and not missing and not extra and sat_cnt == 0 and bad_verdict_cnt == 0 and bad_sha_cnt == 0)
    return {
        "attested_ok": ok,
        "manifest_attested_only": True,
        "lrat_replayed": False,
        "distinct_ids": len(seen),
        "expected_ids": exp_n,
    }


def scan_lean_forbidden(path: Path) -> List[str]:
    txt = path.read_text(encoding="utf-8")
    no_blk = re.sub(r"/-.*?-/", " ", txt, flags=re.S)
    clean = re.sub(r"--[^\n]*", " ", no_blk)
    return [lbl for lbl, pat in FORBIDDEN_LEAN_PATTERNS if re.search(pat, clean, re.M)]


def run_cmd_to_files(cmd: List[str], env: Dict[str, str] | None = None, timeout_s: int = 300) -> Tuple[int, str, str, float]:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as td:
        out_p = Path(td) / "out.txt"
        err_p = Path(td) / "err.txt"
        with out_p.open("wb") as fo, err_p.open("wb") as fe:
            p = subprocess.Popen(cmd, env=env, stdout=fo, stderr=fe)
            rc = p.wait(timeout=timeout_s)
        dt = time.monotonic() - t0
        return rc, out_p.read_text(errors="replace"), err_p.read_text(errors="replace"), dt


def _parse_lean_axioms(out: str) -> Tuple[int, List[Tuple[str, List[str]]]]:
    bad = []
    cnt = 0
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]+)\]", out, re.S):
        cnt += 1
        ax = {tok.strip() for tok in m.group(2).split(",") if tok.strip()}
        if not ax.issubset(STANDARD_AXIOMS):
            bad.append((m.group(1), sorted(ax - STANDARD_AXIOMS)))
    for _ in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        cnt += 1
    return cnt, bad


def main() -> int:
    default_kit = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Verify Erdős #176 and discrepancy threshold v1.2.1 artifacts.")
    ap.add_argument("--kit-dir", default=str(default_kit))
    ap.add_argument("--artifacts-dir", default="", help="Directory containing archived proof bundles (n6_4/, n8_4/, n10_4_exact/, n7_5_exact/, fap3/, fap4/, asym1_4/, sqfree_c2/, n109_rigidity/)")
    ap.add_argument("--cake-lpr", default="", help="Path to HOL4/CakeML cake_lpr binary")
    ap.add_argument("--lean", default="", help="Path to Lean 4.37.0 binary (compiles core + N75OrbitCert + N109SymmCert)")
    ap.add_argument("--lean-all", action="store_true", help="With --lean, also compile LowerBoundCerts.lean (~100 s)")
    ap.add_argument("--cml-heap-mb", type=int, default=1536)
    ap.add_argument("--cml-stack-mb", type=int, default=512)
    ap.add_argument("--require-lrat", action="store_true", help="Fail closed unless all 12 direct dual-encoding LRAT pairs are replayed by cake_lpr and all 3 CnC manifests pass distinct-ID audit")
    args = ap.parse_args()

    kit = Path(args.kit_dir).resolve()
    manifest = json.loads((kit / "MANIFEST.json").read_text(encoding="utf-8"))
    failures: List[str] = []
    report: Dict[str, Any] = {
        "schema": "erdos176.verify_all_report.v1.2.1",
        "exact_values": [],
        "lower_bounds": [],
        "negative_controls": {},
        "lean": {},
    }

    # 1. Mandatory negative controls
    neg_e176_ok = not verify_erdos176([0] + [1] * 20, 6, 4)[0]
    neg_nhap_ok = not verify_nonhom_ap([0] + [1] * 10, 3)[0]
    neg_asym_ok = (not verify_asymmetric([0] + [1] * 10, 1, 4)[0]) and (not verify_asymmetric([0] + [-1] * 10, 1, 4)[0])
    neg_sqf_ok = not verify_sqfree_cms([0] + [1] * 20, "".join("+" if is_squarefree(n) else "0" for n in range(1, 21)), 2)[0]
    report["negative_controls"] = {
        "erdos176_const_rejected": neg_e176_ok,
        "nonhom_ap_const_rejected": neg_nhap_ok,
        "asymmetric_const_rejected": neg_asym_ok,
        "sqfree_cms_const_rejected": neg_sqf_ok,
    }
    if not all(report["negative_controls"].values()):
        failures.append(f"Negative control failure: {report['negative_controls']}")

    want_artifacts = bool(args.artifacts_dir or args.cake_lpr or args.require_lrat)
    want_cake = bool(args.cake_lpr or args.require_lrat)
    cnc_manifests_verified = 0
    cnc_manifests_expected = 0

    # 2. Verify all 8 exact values
    for entry in manifest["exact_values"]:
        eid = entry["id"]
        mode = entry["mode"]
        w_path = kit / entry["witness_file"]
        if not w_path.is_file():
            failures.append(f"{eid}: missing witness {w_path}")
            continue
        w_sha = sha256_file(w_path)
        if w_sha != entry["witness_sha256"]:
            failures.append(f"{eid}: witness SHA mismatch {w_sha} != {entry['witness_sha256']}")
            continue
        a = parse_signs(w_path.read_text(encoding="ascii"))
        if len(a) - 1 != int(entry["witness_length"]):
            failures.append(f"{eid}: witness length {len(a)-1} != {entry['witness_length']}")
            continue

        if mode == "erdos176":
            k, ell = int(entry["params"]["k"]), int(entry["params"]["l"])
            ok, worst, aps = verify_erdos176(a, k, ell)
            meta = {"max_ap_abs_sum": worst, "aps_checked": aps}
        elif mode == "nonhom_ap":
            C = int(entry["params"]["C"])
            ok, worst = verify_nonhom_ap(a, C)
            meta = {"max_discrepancy": worst}
        elif mode == "asymmetric":
            lo_b, hi_b = int(entry["params"]["a"]), int(entry["params"]["b"])
            ok, mn, mx = verify_asymmetric(a, lo_b, hi_b)
            meta = {"min_sum": mn, "max_sum": mx}
        elif mode == "sqfree_cms":
            C = int(entry["params"]["C"])
            wf_path = kit / entry["witness_f_file"]
            wf_sha = sha256_file(wf_path)
            if wf_sha != entry["witness_f_sha256"]:
                failures.append(f"{eid}: witness_f SHA mismatch {wf_sha} != {entry['witness_f_sha256']}")
                continue
            ok, cm_ok, f_match, worst = verify_sqfree_cms(a, wf_path.read_text(encoding="ascii"), C)
            meta = {"completely_multiplicative": cm_ok, "mu2_match": f_match, "max_discrepancy": worst}
        else:
            failures.append(f"{eid}: unsupported mode {mode}")
            continue

        if not ok:
            failures.append(f"{eid}: exact witness verification FAILED ({meta})")
        rec: Dict[str, Any] = {
            "id": eid,
            "label": entry["label"],
            "prior_art_status": entry["prior_art_status"],
            "independent_verification": entry["independent_verification"],
            "witness_ok": ok,
            "witness_sha256": w_sha,
            "metrics": meta,
            "lrat_checks": [],
        }

        is_cnc = entry.get("proof_type") in ("cnc_256_cubes", "cnc_4160_cases")
        if is_cnc:
            cnc_manifests_expected += 1

        if want_artifacts:
            if not args.artifacts_dir or not Path(args.artifacts_dir).is_dir():
                failures.append(f"{eid}: --artifacts-dir missing or not a directory: {args.artifacts_dir!r}")
            else:
                art_dir = Path(args.artifacts_dir) / entry["archive_subdir"]
                if not art_dir.is_dir():
                    failures.append(f"{eid}: missing proof subdir {art_dir}")
                else:
                    if is_cnc:
                        exp_n = 256 if entry["proof_type"] == "cnc_256_cubes" else int(entry.get("expected_cases", 4160))
                        list_key = "cubes" if entry["proof_type"] == "cnc_256_cubes" else "cases"
                        id_key = "root_cube" if entry["proof_type"] == "cnc_256_cubes" else "cid"
                        b_cnf = art_dir / entry["base_cnf_file"]
                        b_man = art_dir / entry["cube_manifest_file"]
                        for lbl, fp, exp in (("base_cnf", b_cnf, entry["base_cnf_sha256"]), ("manifest", b_man, entry["cube_manifest_sha256"])):
                            if not fp.is_file():
                                failures.append(f"{eid}: missing {lbl}: {fp}")
                            elif sha256_file(fp) != exp:
                                failures.append(f"{eid}: {lbl} SHA mismatch")
                        if b_man.is_file():
                            cm = json.loads(b_man.read_text(encoding="utf-8"))
                            att = verify_cnc_manifest_items(cm.get(list_key), id_key, exp_n, eid, failures)
                            att["total_lrat_bytes"] = cm.get("total_lrat_bytes")
                            rec["cnc_manifest_attestation"] = att
                            if att["attested_ok"]:
                                cnc_manifests_verified += 1
                    for enc_name, enc_info in entry.get("unsat_certificates", {}).items():
                        cnf_p = art_dir / enc_info["cnf_file"]
                        lrat_p = art_dir / enc_info["lrat_file"]
                        sha_ok = True
                        for lbl, fp, exp in (("cnf", cnf_p, enc_info["cnf_sha256"]), ("lrat", lrat_p, enc_info["lrat_sha256"])):
                            if not fp.is_file():
                                failures.append(f"{eid}[{enc_name}] missing {lbl}: {fp}")
                                sha_ok = False
                            elif sha256_file(fp) != exp:
                                failures.append(f"{eid}[{enc_name}] {lbl} SHA mismatch")
                                sha_ok = False
                        if want_cake:
                            if not args.cake_lpr or not Path(args.cake_lpr).is_file():
                                failures.append(f"{eid}[{enc_name}] --cake-lpr binary missing: {args.cake_lpr!r}")
                            elif sha_ok:
                                cmd = [
                                    args.cake_lpr,
                                    f"--CML_HEAP_SIZE={args.cml_heap_mb}",
                                    f"--CML_STACK_SIZE={args.cml_stack_mb}",
                                    str(cnf_p),
                                    str(lrat_p),
                                ]
                                rc, out, err, dt = run_cmd_to_files(cmd, timeout_s=300)
                                ver_ok = (rc == 0 and "s VERIFIED UNSAT" in out)
                                if not ver_ok:
                                    failures.append(f"{eid}[{enc_name}] cake_lpr failed rc={rc}")
                                rec["lrat_checks"].append({"encoding": enc_name, "ok": ver_ok, "seconds": round(dt, 3)})
        report["exact_values"].append(rec)

    # 3. Verify all 8 lower bounds
    for entry in manifest["lower_bounds"]:
        lid = entry["id"]
        w_path = kit / entry["witness_file"]
        if not w_path.is_file():
            failures.append(f"{lid}: missing witness {w_path}")
            continue
        w_sha = sha256_file(w_path)
        if w_sha != entry["witness_sha256"]:
            failures.append(f"{lid}: witness SHA mismatch {w_sha} != {entry['witness_sha256']}")
            continue
        a = parse_signs(w_path.read_text(encoding="ascii"))
        if len(a) - 1 != int(entry["witness_length"]):
            failures.append(f"{lid}: witness length {len(a)-1} != {entry['witness_length']}")
            continue
        k, ell = int(entry["params"]["k"]), int(entry["params"]["l"])
        ok, worst, aps = verify_erdos176(a, k, ell)
        if not ok:
            failures.append(f"{lid}: lower-bound witness FAILED (worst={worst}, ell={ell})")
        report["lower_bounds"].append({
            "id": lid,
            "label": entry["label"],
            "prior_art_status": entry["prior_art_status"],
            "independent_verification": entry["independent_verification"],
            "witness_ok": ok,
            "witness_sha256": w_sha,
            "aps_checked": aps,
            "max_ap_abs_sum": worst,
        })

    # 3B. Verify n=109 rigidity n=108 non-template control + 4,560-pair overlap + distinct-ID CnC manifest
    rig_cfg = manifest.get("certified_rigidity")
    if rig_cfg:
        cnc_manifests_expected += 1
        cw_p = kit / rig_cfg["control_108_witness_file"]
        if not cw_p.is_file() or sha256_file(cw_p) != rig_cfg["control_108_witness_sha256"]:
            failures.append("rigidity_n108_control: missing or SHA mismatch")
        else:
            ca = parse_signs(cw_p.read_text(encoding="ascii"))
            cok, cworst, caps = verify_erdos176(ca, 7, 5)
            def _leg(x: int, p: int) -> int:
                r = x % p
                return 0 if r == 0 else (1 if pow(r, (p - 1) // 2, p) == 1 else -1)
            tpls = [[0 if (j - a) % p == 0 else eps * _leg(j - a, p) for j in range(108)] for p in (19, 29) for a in range(p) for eps in (-1, 1)]
            min_ctrl_dis = min(sum(1 for j in range(108) if t[j] != 0 and t[j] != ca[j + 1]) for t in tpls)
            min_pair_dis = min(sum(1 for j in range(108) if t1[j] != 0 and t2[j] != 0 and t1[j] != t2[j]) for i, t1 in enumerate(tpls) for t2 in tpls[i + 1:])
            if not cok or min_ctrl_dis < 1 or min_pair_dis != 37:
                failures.append(f"rigidity_n108_control failed: ok={cok} min_ctrl={min_ctrl_dis} min_pair={min_pair_dis}")
            rig_rep: Dict[str, Any] = {
                "control_108_ok": cok and min_ctrl_dis >= 1,
                "aps_checked": caps,
                "max_ap_abs_sum": cworst,
                "overlap_4560_min_disagreements": min_pair_dis,
            }
            if want_artifacts:
                if not args.artifacts_dir or not Path(args.artifacts_dir).is_dir():
                    failures.append("n109_rigidity: --artifacts-dir missing or not a directory")
                else:
                    rdir = Path(args.artifacts_dir) / rig_cfg["archive_subdir"]
                    if not rdir.is_dir():
                        failures.append(f"n109_rigidity: missing proof subdir {rdir}")
                    else:
                        for lbl, fn, exp in (("base_cnf", rig_cfg["base_cnf_file"], rig_cfg["base_cnf_sha256"]), ("case_manifest", rig_cfg["case_manifest_file"], rig_cfg["case_manifest_sha256"])):
                            fp = rdir / fn
                            if not fp.is_file() or sha256_file(fp) != exp:
                                failures.append(f"n109_rigidity: missing or SHA mismatch for {lbl}")
                        man_p = rdir / rig_cfg["case_manifest_file"]
                        if man_p.is_file():
                            rm_j = json.loads(man_p.read_text(encoding="utf-8"))
                            att = verify_cnc_manifest_items(rm_j.get("cases"), "cid", 2080, "n109_rigidity", failures)
                            att["total_lrat_bytes"] = rm_j.get("total_lrat_bytes")
                            rig_rep["cnc_manifest_attestation"] = att
                            if att["attested_ok"]:
                                cnc_manifests_verified += 1
            report["certified_rigidity"] = rig_rep

    # 4. Audit ALL 4 Lean 4.37.0 modules + live compile of all 4 modules when --lean (--lean-all) is passed!
    lean_cfg = manifest["lean"]
    core_p = kit / lean_cfg["core_module"]["file"]
    lb_p = kit / lean_cfg["lower_bounds_module"]["file"]
    n75_p = kit / lean_cfg["n75_orbit_module"]["file"]
    n109_p = kit / lean_cfg["n109_symm_module"]["file"]
    rec_p = kit / lean_cfg["receipt_file"]

    for lbl, fp, exp_sha in (
        ("core_module", core_p, lean_cfg["core_module"]["sha256"]),
        ("lower_bounds_module", lb_p, lean_cfg["lower_bounds_module"]["sha256"]),
        ("n75_orbit_module", n75_p, lean_cfg["n75_orbit_module"]["sha256"]),
        ("n109_symm_module", n109_p, lean_cfg["n109_symm_module"]["sha256"]),
    ):
        if not fp.is_file():
            failures.append(f"Lean {lbl} missing: {fp}")
            continue
        got = sha256_file(fp)
        if got != exp_sha:
            failures.append(f"Lean {lbl} SHA mismatch: {got} != {exp_sha}")
        forb = scan_lean_forbidden(fp)
        if forb:
            failures.append(f"Lean {lbl} contains forbidden tokens: {forb}")

    lean_rec = json.loads(rec_p.read_text(encoding="utf-8"))
    if lean_rec.get("verdict") != "PASS" or lean_rec.get("exit_code") != 0:
        failures.append("Lean archived receipt verdict != PASS or exit_code != 0")
    if lean_rec.get("nonstandard_axioms") or lean_rec.get("forbidden_tokens_in_code"):
        failures.append("Lean archived receipt reports nonstandard axioms or forbidden tokens")
    if lean_rec.get("theorems_verified_count", 0) < 49:
        failures.append(f"Lean archived receipt theorem count < 49: {lean_rec.get('theorems_verified_count')}")

    report["lean"] = {
        "static_audit_ok": not any("Lean " in f for f in failures),
        "archived_receipt_theorems": lean_rec.get("theorems_verified_count"),
        "live_replay": None,
    }

    if args.lean:
        lean_bin = Path(args.lean).resolve()
        lean_lib = lean_bin.parent.parent / "lib" / "lean"
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            (td_p / "Erdos176CertKit.lean").write_bytes(core_p.read_bytes())
            (td_p / "N75OrbitCert.lean").write_bytes(n75_p.read_bytes())
            (td_p / "N109SymmCert.lean").write_bytes(n109_p.read_bytes())
            env = dict(os.environ, LEAN_PATH=f"{td}:{lean_lib}")

            rc1, out1, err1, dt1 = run_cmd_to_files(
                [str(lean_bin), "-j", "1", "-M", "1536", "-D", "maxHeartbeats=400000",
                 "-R", td, "-o", str(td_p / "Erdos176CertKit.olean"), str(td_p / "Erdos176CertKit.lean")],
                env=env, timeout_s=180,
            )
            t1, bad1 = _parse_lean_axioms(out1)
            core_ok = (rc1 == 0 and not err1.strip() and not bad1 and t1 >= 33 and "warning:" not in out1)
            if not core_ok:
                failures.append(f"Live Lean Erdos176CertKit failed: rc={rc1} thms={t1} bad_ax={bad1}")

            live_info: Dict[str, Any] = {"core_ok": core_ok, "core_theorems": t1, "core_seconds": round(dt1, 3)}
            if core_ok:
                for mod_key, fname, exp_t in (
                    ("n75_orbit", "N75OrbitCert.lean", 3),
                    ("n109_symm", "N109SymmCert.lean", 3),
                ):
                    rcm, outm, errm, dtm = run_cmd_to_files(
                        [str(lean_bin), "-j", "1", "-M", "1536", "-D", "maxHeartbeats=400000", "-R", td, str(td_p / fname)],
                        env=env, timeout_s=180,
                    )
                    tm, badm = _parse_lean_axioms(outm)
                    mok = (rcm == 0 and not errm.strip() and not badm and tm >= exp_t and "warning:" not in outm)
                    if not mok:
                        failures.append(f"Live Lean {fname} failed: rc={rcm} thms={tm} bad_ax={badm}")
                    live_info[f"{mod_key}_ok"] = mok
                    live_info[f"{mod_key}_theorems"] = tm
                    live_info[f"{mod_key}_seconds"] = round(dtm, 3)

                if args.lean_all:
                    (td_p / "LowerBoundCerts.lean").write_bytes(lb_p.read_bytes())
                    rc2, out2, err2, dt2 = run_cmd_to_files(
                        [str(lean_bin), "-j", "1", "-M", "1536", "-R", td, str(td_p / "LowerBoundCerts.lean")],
                        env=env, timeout_s=300,
                    )
                    t2, bad2 = _parse_lean_axioms(out2)
                    lb_ok = (rc2 == 0 and not err2.strip() and not bad2 and t2 >= 10 and "warning:" not in out2)
                    if not lb_ok:
                        failures.append(f"Live Lean LowerBoundCerts failed: rc={rc2} thms={t2} bad_ax={bad2}")
                    live_info.update({"lower_bounds_ok": lb_ok, "lower_bounds_theorems": t2, "lower_bounds_seconds": round(dt2, 3)})
            report["lean"]["live_replay"] = live_info

    expected_lrat_pairs = sum(len(e.get("unsat_certificates", {})) for e in manifest["exact_values"])
    verified_lrat_pairs = sum(sum(1 for lc in r["lrat_checks"] if lc.get("ok")) for r in report["exact_values"])
    if want_cake and verified_lrat_pairs != expected_lrat_pairs:
        failures.append(f"Direct LRAT replay incomplete: {verified_lrat_pairs} != {expected_lrat_pairs}")
    if want_artifacts and cnc_manifests_verified != cnc_manifests_expected:
        failures.append(f"CnC manifest distinct-ID audit incomplete: {cnc_manifests_verified} != {cnc_manifests_expected}")

    report["total_exact_witnesses_verified"] = len(report["exact_values"])
    report["total_lower_bounds_verified"] = len(report["lower_bounds"])
    report["direct_lrat_pairs_expected"] = expected_lrat_pairs
    report["direct_lrat_pairs_verified"] = verified_lrat_pairs
    report["direct_lrat_replay_performed"] = bool(want_cake and verified_lrat_pairs == expected_lrat_pairs and not failures)
    report["cnc_manifests_expected"] = cnc_manifests_expected
    report["cnc_manifests_attested"] = cnc_manifests_verified
    report["cnc_manifest_attested_only"] = bool(want_artifacts)
    report["cnc_lrat_replay_performed"] = False
    report["failures"] = failures

    if failures:
        report["verdict"] = "FAIL"
    elif want_cake:
        report["verdict"] = "PASS_DIRECT_REPLAY_AND_CNC_MANIFEST_ATTESTED"
    elif want_artifacts:
        report["verdict"] = "PASS_WITNESS_AND_MANIFEST_SHA_ONLY"
    else:
        report["verdict"] = "PASS_WITNESS_ONLY"

    print(json.dumps(report, indent=2))
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
