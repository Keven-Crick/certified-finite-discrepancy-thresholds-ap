# Certified Finite Discrepancy Thresholds and Lower-Bound Witnesses for Arithmetic Progressions

- **Author:** Keven Crick (Independent Researcher, `kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))
- **Version:** `v1.1.0` (December 2026; Concept DOI: [10.5281/zenodo.25375106](https://doi.org/10.5281/zenodo.25375106); supersedes `v1.0.0` [10.5281/zenodo.25375107](https://doi.org/10.5281/zenodo.25375107); see `CHANGELOG.md`)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE`)
- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`)
- **Verification Kit:** `repro/` — machine-checkable avoiding witnesses, pure-core Lean `4.37.0` formalizations (`43` verified theorems, standard axioms only, zero Mathlib), `cake_lpr` UNSAT proof manifests, and fail-closed zero-dependency Python 3 verifier (`repro/verify_all.py`) covering **7 certified exact thresholds** and **9 verified lower bounds**.

---

## 1. Side-by-Side Convention Table

Two distinct indexing conventions are standard in the discrepancy literature. To prevent off-by-one ambiguity, every entry records its convention explicitly:

| Convention Family | Quantity | Definition | Witness Length | First UNSAT Size | Relationship |
|---|---|---|---:|---:|---|
| **Track A (First-UNSAT)** | $N(k, \ell)$ (Erdős Problem #176) | **Least** $N \ge 1$ such that every $f : \{1, \dots, N\} \to \{-1, +1\}$ contains a $k$-term AP with $\left|\sum_{i=0}^{k-1} f(a + id)\right| \ge \ell$ | $V - 1$ (for exact $V$) or $L$ (for $N \ge L + 1$) | $V$ | $N(k, \ell) = V \iff$ avoiding witness at $V-1$ and UNSAT at $V$ |
| **Track C1 (Max-Avoiding)** | $f_{\mathrm{AP}}(C)$ (non-homogeneous AP) | **Largest** $N \ge 1$ admitting $f : \{1, \dots, N\} \to \{-1, +1\}$ with $\left|\sum_{i=0}^{m-1} f(a + id)\right| \le C$ over all APs $a + id \subseteq \{1, \dots, N\}$ | $V$ | $V + 1$ | $f_{\mathrm{AP}}(C) = V \iff$ avoiding witness at $V$ and UNSAT at $V+1$ |
| **Track C3 (Max-Avoiding)** | $f(a, b)$ (asymmetric homogeneous AP) | **Largest** $N \ge 1$ admitting $f : \{1, \dots, N\} \to \{-1, +1\}$ with $-a \le \sum_{i=1}^{k} f(di) \le +b$ for all $d, k \ge 1, dk \le N$ | $V$ | $V + 1$ | $f(a, b) = V \iff$ avoiding witness at $V$ and UNSAT at $V+1$ |
| **Track C4 (Max-Avoiding)** | $f_{\mu^2}(C)$ (squarefree-supported CMS) | **Largest** $N \ge 1$ admitting completely multiplicative $g : \mathbb{N} \to \{-1, +1\}$ such that $f(n) = \mu^2(n) g(n)$ satisfies $\left|\sum_{i=1}^{k} f(di)\right| \le C$ for all $d, k \ge 1, dk \le N$ | $V$ | $V + 1$ | $f_{\mu^2}(C) = V \iff$ avoiding witness $g$ at $V$ and UNSAT at $V+1$ |

**Parity collapse in Track A:** For any $k$-term $\pm 1$ sum, $\sum_{i=0}^{k-1} f(a+id) \equiv k \pmod{2}$. Hence $N(k, \ell) = N(k, \ell + 1)$ whenever $k \not\equiv \ell \pmod{2}$ (proved as `DiscrepancyCertCore.forcesDiscrepancyInt_parity_eq` in `repro/lean/Erdos176CertKit.lean`).

---

## 2. Complete Verified Results Table

**Strict Scope Boundary:** $N(10, 4) = N(10, 3) = 102$ is promoted to a certified exact threshold in `v1.1.0` via an exhaustive `256`-cube `shared_totalizer` CaDiCaL 3.1.1 pure-RUP LRAT + `cake_lpr` proof (`7.31 GB` decimal SI LRAT, `0.596` CPU-h). The exact value $N(12, 4) = 145$ is **not** claimed in `v1.1.0`; only its verified avoiding witness ($N(12, 4) \ge 145$) is included (`upper bound unverified`).

### 2A. Certified Exact Thresholds (7 Values)

| Target & Exact Value | Convention | Prior-Art Status | Independent Verification | Avoiding Witness (SHA-256) | UNSAT Proofs (`cake_lpr s VERIFIED UNSAT`) |
|---|---|---|---|---|---|
| **`N(6, 4) = N(6, 3) = 42`** | First-UNSAT (`V-1` SAT, `V` UNSAT) | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python + Lean 4.37.0 | `track_a_exact_k6_l4_N41.txt` (`4a2f3e12…`, Lean `witness_N_6_4_ge_42`) | `seqcount` (`1.12 MB`, `bb23ee20…`) & `totalizer` (`1.10 MB`, `db807d52…`), bundle `n6_4/` |
| **`N(8, 4) = N(8, 3) = 66`** | First-UNSAT (`V-1` SAT, `V` UNSAT) | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python + Lean 4.37.0 | `track_a_exact_k8_l4_N65.txt` (`f7eb2181…`, Lean `witness_N_8_4_ge_66`) | `seqcount` (`38.37 MB`, `4e03c1b8…`) & `totalizer` (`36.48 MB`, `eea95896…`), bundle `n8_4/` |
| **`N(10, 4) = N(10, 3) = 102`** | First-UNSAT (`V-1` SAT, `V` UNSAT) | Unresolved priority — 0 prior hits | 256-cube `shared_totalizer` CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python + Lean 4.37.0 | `track_a_lb_k10_l4_N101.txt` (`f5b569d3…`, Lean `witness_N_10_4_ge_102`; also `72fa3c83…`) | 256/256 cubes `cake_lpr s VERIFIED UNSAT` (`7.31 GB` LRAT, base CNF `59b48546…`, manifest `226e05e0…`), bundle `n10_4_exact/` |
| **`f_AP(3) = 26`** | Max-avoiding (`V` SAT, `V+1` UNSAT) | Unresolved priority — 0 prior hits (small anchor) | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_fap3_C3_N26.txt` (`0be0feae…`, max disc. `3`) | `order` (`63.5 KB`, `60126a42…`) & `automaton` (`98.9 KB`, `49d2cb5e…`), bundle `fap3/` |
| **`f_AP(4) = 60`** | Max-avoiding (`V` SAT, `V+1` UNSAT) | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_fap4_C4_N60.txt` (`bc78345b…`, max disc. `4`) | `order` (`27.73 MB`, `5d91da32…`) & `automaton` (`25.30 MB`, `dc8736c7…`), bundle `fap4/` |
| **`f(1, 4) = 131`** | Max-avoiding (`V` SAT, `V+1` UNSAT) | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_asym_a1_b4_N131.txt` (`86cf1106…`, sums in `[-1, 4]`) | `order` (`744.9 KB`, `446f334c…`) & `automaton` (`783.9 KB`, `bff7732c…`), bundle `asym1_4/` |
| **`f_{mu^2}(2) = 329`** | Max-avoiding (`V` SAT, `V+1` UNSAT) | Unresolved priority — 0 prior hits | Dual-encoding CaDiCaL 3.1.1 LRAT + `cake_lpr`; Python | `track_c_sqfree_C2_N329_g.txt` (`af648b9b…`, `f`: `d6376fd2…`, max disc. `2`) | `order` (`27.3 KB`, `59f6cafc…`) & `automaton` (`25.9 KB`, `da36b0dd…`), bundle `sqfree_c2/` |

### 2B. Verified Lower-Bound Witnesses (9 Bounds — Track A First-UNSAT)

| Target & Lower Bound | Convention | Prior-Art Status | Independent Verification | Witness Length | APs Checked | Max Abs AP Sum | Witness File (SHA-256) | Lean 4.37.0 Theorem (`LowerBoundCerts.lean`) |
|---|---|---|---|---:|---:|---:|---|---|
| **`N(17, 2) >= 274`** | First-UNSAT (`L=273`) | **Reproduces known** (Lystad 2026-08-10; OEIS A398541; Zhang doi:10.5281/zenodo.22883862; upper bound open) | Python + Lean 4.37.0 | `273` | `2,193` | `1 < 2` | `track_a_lb_k17_l2_N273.txt` (`7a47d811…`) | `witness_N_17_2_ge_274` |
| **`N(12, 4) = N(12, 3) >= 145`** | First-UNSAT (`L=144`; upper unverified) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `144` | `871` | `2 < 4` | `track_a_lb_k12_l4_N144.txt` (`6d6dcf91…`) | `witness_N_12_4_ge_145` |
| **`N(9, 5) = N(9, 4) >= 154`** | First-UNSAT (`L=153`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `153` | `1,387` | `3 < 5` | `track_a_lb_k9_l5_N153.txt` (`e67247ce…`) | `witness_N_9_5_ge_154` |
| **`N(7, 5) = N(7, 4) >= 176`** | First-UNSAT (`L=175`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `175` | `2,465` | `3 < 5` | `track_a_lb_k7_l5_N175.txt` (`5e382e96…`) | `witness_N_7_5_ge_176` |
| **`N(8, 6) = N(8, 5) >= 975`** | First-UNSAT (`L=974`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `974` | `67,276` | `4 < 6` | `track_a_lb_k8_l6_N974.txt` (`f08c735e…`; $p=139$ Legendre-window construction) | `witness_N_8_6_ge_975` |
| **`N(14, 4) = N(14, 3) >= 209`** | First-UNSAT (`L=208`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `208` | `1,560` | `2 < 4` | `track_a_lb_k14_l4_N208.txt` (`05786ece…`) | `witness_N_14_4_ge_209` |
| **`N(10, 6) = N(10, 5) >= 190`** | First-UNSAT (`L=189`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `189` | `1,890` | `4 < 6` | `track_a_lb_k10_l6_N189.txt` (`096e2530…`) | `witness_N_10_6_ge_190` |
| **`N(11, 5) = N(11, 4) >= 172`** | First-UNSAT (`L=171`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `171` | `1,377` | `3 < 5` | `track_a_lb_k11_l5_N171.txt` (`fa6449c3…`) | `witness_N_11_5_ge_172` |
| **`N(12, 6) = N(12, 5) >= 255`** | First-UNSAT (`L=254`) | Unresolved priority — 0 prior hits | Python + Lean 4.37.0 | `254` | `2,806` | `4 < 6` | `track_a_lb_k12_l6_N254.txt` (`ec43d2b9…`) | `witness_N_12_6_ge_255` |

---

## 3. Semantic-Fidelity Bridge to `FormalConjectures/ErdosProblems/176.lean`

Pinned upstream reference: `google-deepmind/formal-conjectures`, commit `747e8ae5`, file `FormalConjectures/ErdosProblems/176.lean` (SHA-256 `28db756abd72eb81464e7439f4e727866860f6be0976ee8f55323cbb03c814e6`). Both `repro/lean/Erdos176CertKit.lean` (33 theorems, including `SplitTree.no_avoidsAP_of_all_leaves_unsat` and `avoidsAP_neg_symm`) and `repro/lean/LowerBoundCerts.lean` (10 theorems) use pure Lean `4.37.0` core (`Init` only, zero Mathlib) with exact integer specialization `ForcesDiscrepancyInt k l N` proven equivalent to `¬ ∃ f, AvoidsAP f N k l` (`forcesDiscrepancyInt_iff_no_avoidsAP`). See Section 3 of `latex/main.pdf` for the full term-by-term correspondence.

---

## 4. One-Command Verification (Fail-Closed `v1.1.0`)

```sh
# 1. Verify SHA-256 integrity of every file in the release:
sha256sum --strict -c SHA256SUMS
(cd repro && sha256sum --strict -c SHA256SUMS)

# 2. Witness-only verification (< 0.5 s; explicitly emits verdict: "PASS_WITNESS_ONLY"):
python3 -IB repro/verify_all.py

# 3. Full fail-closed LRAT + Lean live replay (emits verdict: "PASS_FULL_REPLAY";
#    fails closed with exit 1 on any missing, empty, or corrupted proof artifact):
python3 -IB repro/verify_all.py \
  --artifacts-dir /path/to/extracted-unsat-proofs \
  --cake-lpr /path/to/cake_lpr \
  --lean /path/to/lean-4.37.0/bin/lean \
  --lean-all
```

Release assets & reference upstream binaries (not shipped inside the source tree):
- **Compressed dual-encoding UNSAT proof archive (`doi6-v1.0.0-unsat-proofs.tar.xz`):** `31.90 MB`, SHA-256 `d8ab7c77…` (all 24 `.cnf`/`.lrat` files for `N(6,4)`, `N(8,4)`, `f_AP(3)`, `f_AP(4)`, `f(1,4)`, `f_{mu^2}(2)`).
- **`n10_4_exact/` manifest:** Base CNF (`59b48546…`), 256-cube manifest (`226e05e0…`), and archived witness (`72fa3c83…`).
- **Lean `4.37.0`:** `https://github.com/leanprover/lean4/releases/tag/v4.37.0` (`x86_64` `d42bdbe5…`, `aarch64` `05750859…`; recommended `lean -j 1 -M 1536 -D maxHeartbeats=400000`).
- **`cake_lpr`:** `https://github.com/tanyongkiam/cake_lpr` (`x86_64` `aead83bc…`, `aarch64` `ee188bac…`; recommended `--CML_HEAP_SIZE=1536 --CML_STACK_SIZE=512`).

---

## 5. Primary References

- T. F. Bloom, *Erdős Problem #176*, [https://www.erdosproblems.com/176](https://www.erdosproblems.com/176).
- T. Tao, *The Erdős discrepancy problem*, Discrete Analysis (2016), `doi:10.19086/da.609`, `arXiv:1509.05363`.
- B. Konev and A. Lisitsa, *A SAT Attack on the Erdős Discrepancy Conjecture*, SAT 2014, LNCS 8561, pp. 219–226 (`doi:10.1007/978-3-319-09284-3_17`, `arXiv:1402.2184`); and *Computer-aided proof of Erdős discrepancy properties*, Artificial Intelligence 224 (2015), pp. 103–118 (`doi:10.1016/j.artint.2015.03.004`).
- R. Le Bras, C. P. Gomes, and B. Selman, *On the Erdős Discrepancy Problem*, `arXiv:1407.2510` (2014).
- M. Aymone, *The Erdős discrepancy problem over the squarefree and cubefree integers*, Mathematika 68(1) (2022), pp. 51–73 (`doi:10.1112/mtk.12117`, `arXiv:1908.10997`).
- A. Biere et al., *CaDiCaL 2.0*, CAV 2024, LNCS 14681, pp. 133–152 (`doi:10.1007/978-3-031-65627-9_7`).
- Y. K. Tan, M. J. H. Heule, and M. O. Myreen, *Verified Propagation Redundancy and Compositional UNSAT Checking in CakeML*, Int. J. Softw. Tools Technol. Transf. 25(2) (2023), pp. 167–184 (`doi:10.1007/s10009-022-00690-y`).
- L. de Moura and S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE-28, LNCS 12699 (2021), pp. 625–635 (`doi:10.1007/978-3-030-79876-5_37`).
- T. A. Lystad, *OEIS A398541* and *Erdős #176 forum note* (Aug 2026); L. Y. Zhang, *DiscrepancyRecords: a SAT campaign on the discrepancy-2 thresholds $N(k,2)$*, `doi:10.5281/zenodo.22883862` (2026) — cited as prior art for `N(17, 2) >= 274`.
