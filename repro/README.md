# Reproduction and Verification Guide

- **Author:** Keven Crick (ORCID: 0009-0005-1705-5205)

## Quick Self-Contained Check (Python 3 Standard Library Only)

From the root of this verification kit:

```sh
python3 -IB repro/verify_all.py
```

This verifies:
1. SHA-256 digests of all 16 witnesses (17 witness files) plus the `n = 108` non-template control, all 4 Lean 4.37.0 modules, and receipts.
2. Exact arbitrary-precision verification of all 8 exact-threshold witnesses and all 8 lower-bound witnesses across all four problem modes (`erdos176`, `nonhom_ap`, `asymmetric`, `sqfree_cms`), plus constant-sequence negative controls.
3. Static forbidden-token audit of all 4 Lean modules (`repro/lean/Erdos176CertKit.lean` (33 thms), `repro/lean/LowerBoundCerts.lean` (10 thms), `repro/lean/N109SymmCert.lean` (3 thms), `repro/lean/N75OrbitCert.lean` (3 thms); 49 theorems), plus audit of `repro/lean/lean_verification_receipt.json`.

Verdict: `PASS_WITNESS_ONLY`.

## Live Lean 4.37.0 Kernel Replay

```sh
# Erdos176CertKit.lean + N109SymmCert.lean + N75OrbitCert.lean (39 theorems):
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean

# All 4/4 modules including LowerBoundCerts.lean (49 theorems):
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean --lean-all
```

## Release Assets and Live `cake_lpr` UNSAT Proof Replay

Download both release assets into a directory `ASSETS`:

- `doi6-v1.0.0-unsat-proofs.tar.xz`: **GitHub Release only** (https://github.com/Keven-Crick/certified-finite-discrepancy-thresholds-ap/releases); it is not deposited on Zenodo.
- `doi6-v1.2.0-cnc-cert-manifests.tar.xz`: the Zenodo record (concept DOI 10.5281/zenodo.25375106) **and** the GitHub Release.

Audit the archive member paths against the `verify_all.py` pins (reads the archives; extracts nothing):

```sh
python3 -IB repro/check_release_assets.py --assets-dir ASSETS
# -> verdict "PASS_RELEASE_ASSET_MEMBERS"
```

Then extract both into one directory `DIR`:

```sh
mkdir DIR
tar -xJf ASSETS/doi6-v1.0.0-unsat-proofs.tar.xz -C DIR          # n6_4/, n8_4/, fap3/, fap4/, asym1_4/, sqfree_c2/
tar -xJf ASSETS/doi6-v1.2.0-cnc-cert-manifests.tar.xz -C DIR    # n10_4_exact/, n7_5_exact/, n109_rigidity/
```

SHA-256 digests, sizes, and hosting locations of both assets are pinned in `repro/ARTIFACTS_MANIFEST.json` (mirrored in `MANIFEST.json` `release_assets`), which also lists every extracted file with its SHA-256.

```sh
# Manifest/SHA mode: all 24 direct CNF/LRAT digests + exact 0..N-1 coverage of all 3 CnC manifests
python3 -IB repro/verify_all.py --artifacts-dir DIR
# -> verdict "PASS_WITNESS_AND_MANIFEST_SHA_ONLY"

# Full direct replay: all 12 dual-encoding CNF+LRAT pairs through HOL4/CakeML cake_lpr
python3 -IB repro/verify_all.py --artifacts-dir DIR --cake-lpr /path/to/cake_lpr --require-lrat \
  --cml-heap-mb 1536 --cml-stack-mb 512
# -> verdict "PASS_DIRECT_REPLAY_AND_CNC_MANIFEST_ATTESTED"
#    (direct_lrat_replay_performed: true, cnc_manifest_attested_only: true, cnc_lrat_replay_performed: false)
```

The raw cube-and-conquer LRAT streams were verified by `cake_lpr` during generation and are not shipped; `verify_all.py` attests their per-cube/per-case manifests (`n10_4_exact` 0..255, `n7_5_exact` 0..4159, `n109_rigidity` 0..2079) and never claims to replay them.

## CnC Manifest Pin Controls

```sh
python3 -IB repro/check_cnc_pins.py --artifacts-dir DIR
# -> verdict "PASS_CNC_PIN_CONTROLS"
```

Checks that `repro/ARTIFACTS_MANIFEST.json` lists exactly the extracted files with matching SHA-256 digests, that `verify_all.py --artifacts-dir DIR` passes with 3/3 CnC manifests attested, and that a wrong manifest file name or wrong manifest SHA-256 for any of the 3 CnC entries makes `verify_all.py` exit 1 (6/6 negative controls rejected).
