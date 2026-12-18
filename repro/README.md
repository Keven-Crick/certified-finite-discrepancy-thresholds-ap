# Reproduction and Verification Guide

- **Author:** Keven Crick (ORCID: 0009-0005-1705-5205)

## Quick Self-Contained Check (< 0.5 s, Python 3 Standard Library Only)

From the root of this verification kit:

```sh
python3 -IB repro/verify_all.py
```

This verifies:
1. SHA-256 digests of all 16 witnesses (17 witness files), Lean 4.37.0 modules, and receipts.
2. Exact arbitrary-precision verification of all 6 exact-threshold witnesses and all 10 lower-bound witnesses across all four problem modes (`erdos176`, `nonhom_ap`, `asymmetric`, `sqfree_cms`), plus constant-sequence negative controls.
3. Static forbidden-token audit of `repro/lean/Erdos176CertKit.lean` and `repro/lean/LowerBoundCerts.lean`, plus audit of `repro/lean/lean_verification_receipt.json`.

## Live Lean 4.37.0 Kernel Replay

```sh
# Core soundness, dihedral symmetry breaking, and N(6,4)=42 / N(8,4)=66 witnesses (~4 s, < 300 MiB RAM):
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean

# Core + all 10 additional lower-bound witness theorems (~105 s, <= 1.5 GiB RAM under -M 1536):
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean --lean-all
```

## Live `cake_lpr` UNSAT Proof Replay

Point `--artifacts-dir` at the extracted directory containing `n6_4/`, `n8_4/`, `fap3/` (and additional archived Track C folders as attached) and `--cake-lpr` at your HOL4/CakeML `cake_lpr` binary:

```sh
python3 -IB repro/verify_all.py   --artifacts-dir /path/to/artifacts   --cake-lpr /path/to/cake_lpr   --cml-heap-mb 1536 --cml-stack-mb 512
```
