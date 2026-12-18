# Changelog

All notable changes to *Certified Finite Discrepancy Thresholds and Lower-Bound Witnesses for Arithmetic Progressions* (Concept DOI: [10.5281/zenodo.25375106](https://doi.org/10.5281/zenodo.25375106)).

## [1.2.2] - 2026-12-18

### Fixed
- **CnC manifest pins now match the published release asset `doi6-v1.2.0-cnc-cert-manifests.tar.xz` (`05be60e2…`):** In `v1.2.1`, `MANIFEST.json` and `repro/ARTIFACTS_MANIFEST.json` pinned manifest file names and SHA-256 digests (`n10_4_exact_manifest.json` `226e05e0…`, `n7_5_exact_manifest.json` `617ce060…`, `n109_rigidity_manifest.json` `2adab8f7…`) that differ from the files shipped in that asset, so `python3 -IB repro/verify_all.py --artifacts-dir DIR` on the extracted release assets exited `1` with `0 / 3` CnC manifests attested. The pins now name the shipped files: `n10_4_exact/n10_4_exact_cubes.json` (`02d9437b…`), `n7_5_exact/n7_5_exact_cases.json` (`d6051d7e…`), and `n109_rigidity/n109_rigidity_cases.json` (`bf0a93f7…`). The shipped files carry the same `256` / `4,160` / `2,080` rows with identical IDs, CNF/LRAT SHA-256 digests, LRAT sizes, and `cake_lpr` verdicts. Both release assets are unchanged.
- **`repro/ARTIFACTS_MANIFEST.json`:** `size_bytes` of `doi6-v1.0.0-unsat-proofs.tar.xz` (`d8ab7c77…`) corrected from `31896000` to `31898152`. `archived_bundles` now lists exactly the files contained in the two release assets (removed entries for files not shipped in them: `n109_rigidity/`: `full_cert_readout_r4.json`; `n10_4_exact/`: `full_cert_readout_r2.json`, `witness_k10_l4_N101.txt`; `n7_5_exact/`: `full_cert_readout_r1.json`, `witness_k7_l5_N175.txt`).
- **`repro/README.md`:** Counts updated to the current kit: `8` exact-threshold witnesses, `8` lower-bound witnesses, and `4` Lean modules (`49` theorems); the replay section now names both release assets and the `--require-lrat` command.
- **Release-asset hosting stated explicitly:** `README.md`, `repro/README.md`, `repro/ARTIFACTS_MANIFEST.json` (`hosted_at`), and a new `MANIFEST.json` `release_assets` block record that `doi6-v1.0.0-unsat-proofs.tar.xz` (`31.90 MB`) is hosted on the GitHub Release only (not deposited on Zenodo), and `doi6-v1.2.0-cnc-cert-manifests.tar.xz` (`0.63 MB`) is attached to both the Zenodo record and the GitHub Release.

### Added
- **`repro/check_release_assets.py`:** Reads the two downloaded `.tar.xz` assets without extracting them and requires their SHA-256/size pins, safe member types/paths, exact equality between archive member paths and the artifact paths pinned for `verify_all.py` (`30 / 30`, with streamed per-member SHA-256), and agreement with `tar -tvf` when available.
- **`repro/check_cnc_pins.py`:** Regression negative control. Checks `repro/ARTIFACTS_MANIFEST.json` against the extracted release assets, requires `verify_all.py --artifacts-dir DIR` to pass with `3 / 3` CnC manifests attested, and requires a wrong manifest file name or wrong manifest SHA-256 for each of the 3 CnC entries to fail (`6 / 6` rejected).

### Unchanged
- All scientific results, `repro/verify_all.py` (byte-identical to `v1.2.1`, SHA-256 `84c4db34…`; verdict labels unchanged), Lean modules, witnesses, receipts. Manuscript sources and PDF in `latex/` updated to `v1.2.2` with aligned public CnC manifest prefixes (`02d9437b`, `d6051d7e`, `bf0a93f7`) and exact release-asset hosting disclosures.

## [1.2.1] - 2026-12-18

### Fixed
- **Honest verdict split in `repro/verify_all.py`:** Replaced `PASS_FULL_REPLAY` with `PASS_DIRECT_REPLAY_AND_CNC_MANIFEST_ATTESTED` (with explicit `direct_lrat_replay_performed: true`, `cnc_manifest_attested_only: true`, `cnc_lrat_replay_performed: false`) so `verify_all.py` never claims live LRAT replay of the 3 cube-and-conquer proofs whose `10.96 GB` raw LRAT streams were `cake_lpr`-verified during generation and are not shipped.
- **Strict distinct-ID & exact-coverage checks on all 3 CnC manifests (`n10_4_exact`, `n7_5_exact`, `n109_rigidity`):** Enforces exact `0..N-1` ID coverage (`0..255`, `0..4159`, `0..2079`), zero duplicate IDs, zero SAT/unresolved rows, valid 64-hex `cnf_sha256`/`lrat_sha256`, positive `lrat_bytes`, and 100% `s VERIFIED UNSAT` verdicts (exiting `1` on any defect).
- **Live Lean `4.37.0` compilation of all 4 pure-core modules:** `--lean` now live-compiles `Erdos176CertKit.lean` (`33` thms) + `N75OrbitCert.lean` (`3` thms) + `N109SymmCert.lean` (`3` thms) (`~6 s`), and `--lean --lean-all` compiles all 4 modules including `LowerBoundCerts.lean` (`49 / 49` theorems).
- **Clarified `README.md`:** Explicitly states that the `10.96 GB` raw CnC LRAT streams were verified by `cake_lpr` during generation and are not shipped (while all base CNFs and per-case SHA/verdict manifests are shipped in `doi6-v1.2.0-cnc-cert-manifests.tar.xz`).

## [1.2.0] - 2026-12-18

### Added
- **Exact certification `N(7, 5) = N(7, 4) = 176`:** Promoted from lower-bound-only (`>= 176`) to a fully certified exact threshold via an exhaustive `4,160`-case 14-variable even-length dihedral orbit partition (`repro/lean/N75OrbitCert.lean`, pure Lean 4.37.0 `Init` core, 3 theorems, standard axioms only) over the direct 6-of-7 CNF (`176` vars, `34,916` clauses, base CNF `b1f4f986…`), with all `4,160 / 4,160` cases refuted by CaDiCaL 3.1.1 LRAT and verified by HOL4/CakeML `cake_lpr` (`s VERIFIED UNSAT`, `2.52 GB` LRAT, `0.192` CPU-hours), paired with Lean-certified `N = 175` witness `witness_N_7_5_ge_176` (`5e382e96…`).
- **Machine-certified `n = 109` 96-template rigidity theorem (`k = 7, l = 5`):** Proves every `(7, 5)`-avoiding `±1`-coloring of `{1, ..., 109}` lies in one of the 96 mod-19 / mod-29 quadratic-character templates with flexible zero class (`2,928` colorings), sharp at `n = 108` (`repro/witnesses/rigidity_n108_non_template_control.txt`, `616ef514…`). Certified via `repro/lean/N109SymmCert.lean` (pure Lean 4.37.0 core, 3 theorems, standard axioms only) + all `2,080 / 2,080` canonical 13-variable center dihedral cases refuted by CaDiCaL 3.1.1 LRAT and verified by `cake_lpr` (`s VERIFIED UNSAT`, `1.13 GB` LRAT, `0.072` CPU-hours), plus verified `4,560`-pair `n = 108` overlap bound (`min = 37` jointly fixed disagreements).
- **Second compressed release asset (`doi6-v1.2.0-cnc-cert-manifests.tar.xz`, `0.63 MB`, SHA-256 `05be60e2…`):** Bundles all three cube-and-conquer base CNFs and full per-cube/per-case `cake_lpr` SHA-256 manifests for `n10_4_exact/`, `n7_5_exact/`, and `n109_rigidity/`, complementing `doi6-v1.0.0-unsat-proofs.tar.xz` (`31.90 MB`, `d8ab7c77…`).
- **Expanded Lean 4.37.0 formalization (`49` verified theorems across 4 pure-core modules):** Added `repro/lean/N75OrbitCert.lean` and `repro/lean/N109SymmCert.lean` (zero Mathlib, standard axioms only).

### Scope Unchanged
- `N(12, 4) = N(12, 3) >= 145` remains strictly lower-bound-only (`upper bound unverified`).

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
