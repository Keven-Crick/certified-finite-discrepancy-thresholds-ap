# Changelog

All notable changes to *Certified Finite Discrepancy Thresholds and Lower-Bound Witnesses for Arithmetic Progressions* (Concept DOI: [10.5281/zenodo.25375106](https://doi.org/10.5281/zenodo.25375106)).

## [1.1.0] - 2026-12-18

### Added
- **Exact certification `N(10, 4) = N(10, 3) = 102`:** Promoted from lower-bound-only (`>= 102` in `v1.0.0`) to a fully certified exact threshold via an exhaustive `256`-cube (`depth = 8`, `root_split_vars = [48..55]`, `sign_x1` symmetry breaking) `shared_totalizer` CaDiCaL 3.1.1 LRAT + HOL4/CakeML `cake_lpr` (`s VERIFIED UNSAT`) proof (`7,312,920,812` bytes LRAT, `0.596` CPU-hours total), linked to `ForcesDiscrepancyInt` via Lean 4.37.0 `SplitTree.no_avoidsAP_of_all_leaves_unsat` and `witness_N_10_4_ge_102`. Note: `N(12, 4) = N(12, 3) >= 145` remains lower-bound-only (`upper bound unverified`).
- **Compressed UNSAT proof release asset (`doi6-v1.0.0-unsat-proofs.tar.xz`):** Deterministic `31.90 MB` `.tar.xz` archive (SHA-256 `d8ab7c77…`) containing all 24 dual-encoding UNSAT `.cnf`/`.lrat` files for `N(6,4)=42`, `N(8,4)=66`, `f_AP(3)=26`, `f_AP(4)=60`, `f(1,4)=131`, and `f_{mu^2}(2)=329`.
- **Archive manifest for `n10_4_exact/`:** Base CNF (`59b48546…`), all 256 per-cube `cnf_sha256`/`lrat_sha256` digests (`n10_4_exact_manifest.json` `226e05e0…`), and independent `N=101` avoiding witness (`72fa3c83…` alongside Lean-certified `f5b569d3…`).

### Changed
- **Fail-closed `repro/verify_all.py`:** Default zero-argument mode now explicitly reports `verdict: "PASS_WITNESS_ONLY"` (`lrat_replay_performed: false`, `lrat_pairs_verified: 0`) so it can never be mistaken for a full UNSAT proof replay. Passing `--artifacts-dir`, `--cake-lpr`, or `--require-lrat` now fails closed (`exit 1`, `verdict: "FAIL"`) on any missing, empty, or incomplete proof directory, missing/corrupted `.cnf`/`.lrat` file, or missing/failed `cake_lpr` invocation, emitting `verdict: "PASS_FULL_REPLAY"` only when all 12 dual-encoding `.cnf`/`.lrat` pairs pass `cake_lpr s VERIFIED UNSAT` and the `n10_4_exact` 256-cube manifest verifies.
- **Clarified verification documentation:** Narrowed wording in `README.md` and `repro/README.md` to explicitly distinguish witness-only verification (`PASS_WITNESS_ONLY`) from full `cake_lpr` proof replay (`PASS_FULL_REPLAY`).

## [1.0.0] - 2026-12-18
- Initial Zenodo release ([10.5281/zenodo.25375107](https://doi.org/10.5281/zenodo.25375107)): 6 exact dual-encoding `cake_lpr`-certified thresholds (`N(6,4)=42`, `N(8,4)=66`, `f_AP(3)=26`, `f_AP(4)=60`, `f(1,4)=131`, `f_{mu^2}(2)=329`), 10 verified Track A lower-bound witnesses, and 43 pure-core Lean 4.37.0 theorems.
