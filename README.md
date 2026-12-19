# Certified Finite Discrepancy Thresholds and Lower-Bound Witnesses for Arithmetic Progressions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25389578.svg)](https://doi.org/10.5281/zenodo.25389578) · **Zenodo (PDF + archive):** [10.5281/zenodo.25389578](https://zenodo.org/records/25389578) (Concept DOI: [10.5281/zenodo.25375106](https://doi.org/10.5281/zenodo.25375106)) · **Writeup:** [kevencrick.com/p/certified-finite-discrepancy-thresholds-ap/](https://kevencrick.com/p/certified-finite-discrepancy-thresholds-ap/)

- **Author:** Keven Crick (Independent Researcher, `kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))
- **Version:** `v1.2.2` (December 2026; Concept DOI: [10.5281/zenodo.25375106](https://doi.org/10.5281/zenodo.25375106); corrective release over `v1.2.1` [10.5281/zenodo.25379995](https://doi.org/10.5281/zenodo.25379995) fixing the CnC manifest pins so `verify_all.py --artifacts-dir` passes on the published release assets, over `v1.2.0` [10.5281/zenodo.25378305](https://doi.org/10.5281/zenodo.25378305), `v1.1.0` [10.5281/zenodo.25376330](https://doi.org/10.5281/zenodo.25376330), and `v1.0.0` [10.5281/zenodo.25375107](https://doi.org/10.5281/zenodo.25375107); scientific results unchanged; see `CHANGELOG.md`)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE`)
- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`)
- **Verification Kit:** `repro/` — machine-checkable avoiding witnesses, pure-core Lean `4.37.0` formalizations (`49` verified theorems across `4` modules, standard axioms only, zero Mathlib), `cake_lpr` UNSAT proof manifests, and fail-closed zero-dependency Python 3 verifier (`repro/verify_all.py`) covering **8 certified exact thresholds**, a separately scoped **machine-certified `n = 109` 96-template rigidity theorem (`k = 7, l = 5`)**, and **8 verified lower bounds**.

---

## Attribution and Related Work

- **Parity Collapse:** Proposition 3 (*Parity Collapse*) generalizes the parity argument of M. J. Goss, Jr. ([`doi:10.5281/zenodo.21430486`](https://doi.org/10.5281/zenodo.21430486) [v4.1] / Concept [`20763837`](https://doi.org/10.5281/zenodo.20763837), July 2026), who used it for even `k` to reduce `N(k,2)` to Spencer's `N(k,1)` and introduced the name *"The Parity Collapse"*; Goss also determined `N(k,2)` for odd `k <= 11`.
- **`N(k,2)` sequence:** OEIS [`A398541`](https://oeis.org/A398541) (T. A. Lystad, with standalone DRAT-certificate records [`doi:10.5281/zenodo.21739847`](https://doi.org/10.5281/zenodo.21739847), [`21756090`](https://doi.org/10.5281/zenodo.21756090), [`21761884`](https://doi.org/10.5281/zenodo.21761884)), extended by Zhang ([`doi:10.5281/zenodo.22883862`](https://doi.org/10.5281/zenodo.22883862)).
- **Claimed asymptotic work (not verified here):** contemporaneous Lean work *claims* asymptotic forcing bounds on `N(k,2)` (`AItoBit`, Palomar record `PALOMAR-2026-12-12-000047`; H. Tu, `github.com/thpvz1437/erdos-176-quadratic-discrepancy`); these concern growth rates, not the finite exact values certified here.
- **Status of Erdős #176:** open. Part 1 has a claimed, unverified negative answer on [`erdosproblems.com/176`](https://www.erdosproblems.com/176), which concerns asymptotics and does not affect the finite exact values here.
- **Manifest hashes:** the CnC manifest hash prefixes in Section 2A match the shipped `MANIFEST.json` / `repro/ARTIFACTS_MANIFEST.json`.

Priority is unassessed.

---

## 1. Side-by-Side Convention Table

| Convention Family | Quantity | Definition | Witness Length | First UNSAT Size | Relationship |
|---|---|---|---:|---:|---|
| **Track A (First-UNSAT)** | $N(k, \ell)$ (Erdős Problem #176) | **Least** $N \ge 1$ such that every $f : \{1, \dots, N\} \to \{-1, +1\}$ contains a $k$-term AP with $\left|\sum_{i=0}^{k-1} f(a + id)\right| \ge \ell$ | $V - 1$ (exact) or $L$ (LB) | $V$ | $N(k, \ell) = V \iff$ avoiding witness at $V-1$ and UNSAT at $V$ |
| **Track C1 (Max-Avoiding)** | $f_{\mathrm{AP}}(C)$ (non-homogeneous AP) | **Largest** $N \ge 1$ admitting $f : \{1, \dots, N\} \to \{-1, +1\}$ with $\left|\sum_{i=0}^{m-1} f(a + id)\right| \le C$ over all APs in $\{1, \dots, N\}$ | $V$ | $V + 1$ | $f_{\mathrm{AP}}(C) = V \iff$ avoiding witness at $V$ and UNSAT at $V+1$ |
| **Track C3 (Max-Avoiding)** | $f(a, b)$ (asymmetric homogeneous AP) | **Largest** $N \ge 1$ admitting $f : \{1, \dots, N\} \to \{-1, +1\}$ with $-a \le \sum_{i=1}^{k} f(di) \le +b$ for all $dk \le N$ | $V$ | $V + 1$ | $f(a, b) = V \iff$ avoiding witness at $V$ and UNSAT at $V+1$ |
| **Track C4 (Max-Avoiding)** | $f_{\mu^2}(C)$ (squarefree-supported CMS) | **Largest** $N \ge 1$ admitting completely multiplicative $g : \mathbb{N} \to \{-1, +1\}$ with $f = \mu^2 g$ satisfying $\left|\sum_{i=1}^{k} f(di)\right| \le C$ | $V$ | $V + 1$ | $f_{\mu^2}(C) = V \iff$ avoiding witness $g$ at $V$ and UNSAT at $V+1$ |

---

## 2. Complete Verified Results Table

**Strict Scope Boundary:** $N(7, 5) = N(7, 4) = 176$ is a certified exact threshold (`4,160 / 4,160` even-dihedral orbit cases `cake_lpr s VERIFIED UNSAT`, `2.52 GB` LRAT, `0.192` CPU-h, Lean `N75OrbitCert.lean`), alongside the separately scoped machine-certified **`n = 109` 96-template rigidity theorem** (Section 2B). The exact value $N(12, 4) = 145$ is **not** claimed; only its verified avoiding witness ($N(12, 4) \ge 145$) is included (`upper bound unverified`). `v1.2.1` hardens `repro/verify_all.py` without changing any scientific result (see `CHANGELOG.md`).

### 2A. Certified Exact Thresholds (8 Values)

| Target & Exact Value | Convention | Prior-Art Status | Independent Verification | Avoiding Witness (SHA-256) | UNSAT Proofs (`cake_lpr s VERIFIED UNSAT`) |
|---|---|---|---|---|---|
| **`N(6, 4) = N(6, 3) = 42`** | First-UNSAT | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python + Lean 4.37.0 | `track_a_exact_k6_l4_N41.txt` (`4a2f3e12…`) | `seqcount` (`1.12 MB`, `bb23ee20…`) & `totalizer` (`1.10 MB`, `db807d52…`), bundle `n6_4/` |
| **`N(8, 4) = N(8, 3) = 66`** | First-UNSAT | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python + Lean 4.37.0 | `track_a_exact_k8_l4_N65.txt` (`f7eb2181…`) | `seqcount` (`38.37 MB`, `4e03c1b8…`) & `totalizer` (`36.48 MB`, `eea95896…`), bundle `n8_4/` |
| **`N(10, 4) = N(10, 3) = 102`** | First-UNSAT | Unresolved priority — 0 prior hits | 256-cube `shared_totalizer` CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python + Lean 4.37.0 | `track_a_lb_k10_l4_N101.txt` (`f5b569d3…`) | 256/256 cubes `cake_lpr` (`7.31 GB` LRAT, CNF `59b48546…`, manifest `02d9437b…`), `n10_4_exact/` |
| **`N(7, 5) = N(7, 4) = 176`** | First-UNSAT | Unresolved priority — 0 prior hits | 4,160-case direct 6-of-7 even-dihedral LRAT + `cake_lpr`; Python + Lean 4.37.0 (`N75OrbitCert`) | `track_a_lb_k7_l5_N175.txt` (`5e382e96…`) | 4,160/4,160 cases `cake_lpr` (`2.52 GB` LRAT, CNF `b1f4f986…`, manifest `d6051d7e…`), `n7_5_exact/` |
| **`f_AP(3) = 26`** | Max-avoiding | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_fap3_C3_N26.txt` (`0be0feae…`) | `order` (`63.5 KB`, `60126a42…`) & `automaton` (`98.9 KB`, `49d2cb5e…`), bundle `fap3/` |
| **`f_AP(4) = 60`** | Max-avoiding | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_fap4_C4_N60.txt` (`bc78345b…`) | `order` (`27.73 MB`, `5d91da32…`) & `automaton` (`25.30 MB`, `dc8736c7…`), bundle `fap4/` |
| **`f(1, 4) = 131`** | Max-avoiding | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_asym_a1_b4_N131.txt` (`86cf1106…`) | `order` (`744.9 KB`, `446f334c…`) & `automaton` (`783.9 KB`, `bff7732c…`), bundle `asym1_4/` |
| **`f_{mu^2}(2) = 329`** | Max-avoiding | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_sqfree_C2_N329_g.txt` (`af648b9b…`, `f`: `d6376fd2…`) | `order` (`27.3 KB`, `59f6cafc…`) & `automaton` (`25.9 KB`, `da36b0dd…`), bundle `sqfree_c2/` |

### 2B. Machine-Certified Structural Rigidity Theorem (Separate Scope)

- **`n = 109` Mod-19 / Mod-29 96-Template Rigidity (`k = 7, l = 5`):** Every `(7, 5)`-avoiding `±1`-coloring of `{1, ..., 109}` matches one of the 96 mod-19 / mod-29 quadratic-character templates with flexible zero class (`2,928` colorings). Sharp at `n = 108` (`repro/witnesses/rigidity_n108_non_template_control.txt`, `616ef514…`).
  - **Machine-certified scope:** `repro/lean/N109SymmCert.lean` (`6eae8481…`, 3 pure-core Lean `4.37.0` theorems, standard axioms only) + all `2,080 / 2,080` canonical 13-var center cases refuted by CaDiCaL 3.1.1 LRAT and verified by `cake_lpr` (`1.13 GB` LRAT, `0.072` CPU-h, base CNF `90185e76…`, manifest `bf0a93f7…`).
  - **Desk-reviewed / computationally checked downstream consequences (outside Lean/LRAT):** `4,560`-pair `n = 108` overlap bound (`min = 37` jointly fixed disagreements) and sliding-window propagation for $n > 109$; kept explicitly separate from the Lean/LRAT-certified rigidity theorem at `n = 109`.

### 2C. Verified Lower-Bound Witnesses (8 Remaining Bounds — Track A First-UNSAT)

| Target & Lower Bound | Prior-Art Status | Witness Length | APs Checked | Max Abs AP Sum | Witness File (SHA-256) | Lean 4.37.0 Theorem (`LowerBoundCerts.lean`) |
|---|---|---:|---:|---:|---|---|
| **`N(17, 2) >= 274`** | **Reproduces known** (Lystad 2026-08-10; OEIS A398541; Zhang doi:10.5281/zenodo.22883862) | `273` | `2,193` | `1 < 2` | `track_a_lb_k17_l2_N273.txt` (`7a47d811…`) | `witness_N_17_2_ge_274` |
| **`N(12, 4) = N(12, 3) >= 145`** | Unresolved priority — 0 prior hits (`upper bound unverified`) | `144` | `871` | `2 < 4` | `track_a_lb_k12_l4_N144.txt` (`6d6dcf91…`) | `witness_N_12_4_ge_145` |
| **`N(14, 4) = N(14, 3) >= 209`** | Unresolved priority — 0 prior hits | `208` | `1,560` | `2 < 4` | `track_a_lb_k14_l4_N208.txt` (`05786ece…`) | `witness_N_14_4_ge_209` |
| **`N(9, 5) = N(9, 4) >= 154`** | Unresolved priority — 0 prior hits | `153` | `1,387` | `3 < 5` | `track_a_lb_k9_l5_N153.txt` (`e67247ce…`) | `witness_N_9_5_ge_154` |
| **`N(11, 5) = N(11, 4) >= 172`** | Unresolved priority — 0 prior hits | `171` | `1,377` | `3 < 5` | `track_a_lb_k11_l5_N171.txt` (`fa6449c3…`) | `witness_N_11_5_ge_172` |
| **`N(8, 6) = N(8, 5) >= 975`** | Unresolved priority — 0 prior hits | `974` | `67,276` | `4 < 6` | `track_a_lb_k8_l6_N974.txt` (`f08c735e…`) | `witness_N_8_6_ge_975` |
| **`N(10, 6) = N(10, 5) >= 190`** | Unresolved priority — 0 prior hits | `189` | `1,890` | `4 < 6` | `track_a_lb_k10_l6_N189.txt` (`096e2530…`) | `witness_N_10_6_ge_190` |
| **`N(12, 6) = N(12, 5) >= 255`** | Unresolved priority — 0 prior hits | `254` | `2,806` | `4 < 6` | `track_a_lb_k12_l6_N254.txt` (`ec43d2b9…`) | `witness_N_12_6_ge_255` |

---

## 3. One-Command Verification & Compressed Release Assets

```sh
sha256sum --strict -c SHA256SUMS
(cd repro && sha256sum --strict -c SHA256SUMS)
python3 -IB repro/verify_all.py                      # emits verdict: "PASS_WITNESS_ONLY" (direct_lrat_replay_performed: false, cnc_lrat_replay_performed: false)
python3 -IB repro/verify_all.py --artifacts-dir DIR --cake-lpr ... --require-lrat --lean ... --lean-all
# emits verdict: "PASS_DIRECT_REPLAY_AND_CNC_MANIFEST_ATTESTED" (12/12 direct LRAT pairs replayed; 3/3 CnC manifests 0..N-1 attested; 4/4 Lean modules live-compiled)
```

Direct compressed release assets (not shipped inside the lightweight source tree; extract both into one directory `DIR`; sizes, SHA-256 digests and every extracted file are pinned in `repro/ARTIFACTS_MANIFEST.json`; `python3 -IB repro/check_cnc_pins.py --artifacts-dir DIR` runs the CnC manifest pin controls; `python3 -IB repro/check_release_assets.py --assets-dir ASSETS` audits the member paths of the downloaded `.tar.xz` files against the `verify_all.py` pins):
- `doi6-v1.0.0-unsat-proofs.tar.xz` (`31.90 MB`, SHA-256 `d8ab7c77…`) — **hosted on the GitHub Release only (https://github.com/Keven-Crick/certified-finite-discrepancy-thresholds-ap/releases); not deposited on Zenodo**: all 24 dual-encoding `.cnf`/`.lrat` proof files (`n6_4`, `n8_4`, `fap3`, `fap4`, `asym1_4`, `sqfree_c2`), live-replayed by `cake_lpr`.
- `doi6-v1.2.0-cnc-cert-manifests.tar.xz` (`0.63 MB`, SHA-256 `05be60e2…`) — **hosted on both the Zenodo record (concept DOI [10.5281/zenodo.25375106](https://doi.org/10.5281/zenodo.25375106)) and the GitHub Release**: base CNFs and full per-cube/per-case `cake_lpr` SHA-256 manifests for `n10_4_exact` (`0..255`), `n7_5_exact` (`0..4159`), and `n109_rigidity` (`0..2079`). **Raw CnC LRAT disclosure:** The `10.96 GB` raw cube-and-conquer LRAT streams (`7.31 GB` + `2.52 GB` + `1.13 GB`) were verified by `cake_lpr` during generation and are not shipped in the release bundle (available on request; `verify_all.py` therefore reports `cnc_lrat_replay_performed: false` and never claims full CnC LRAT replay).
