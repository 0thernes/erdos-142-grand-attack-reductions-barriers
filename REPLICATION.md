# Replication Guide

Every proof, axiom audit, multi-kernel check, tamper probe, exact-arithmetic oracle calculation, publication figure, PDF monograph, and cryptographic digest in this repository can be replicated deterministically from scratch.

## Current files and the historical timestamp

For this revision, check [MANIFEST.sha256](MANIFEST.sha256) on an LF checkout
with `sha256sum -c MANIFEST.sha256`. It lists every tracked file except
itself. The entries hash the exact file contents stored by Git. Record the
commit ID with your results.

[CHECKSUMS.sha256](CHECKSUMS.sha256) and the adjacent `.tsr` and `.ots`
files preserve an earlier timestamp submission. Those receipts concern
the original list, whose SHA-256 digest is
`8fcaddfa527bb59a1711de4a6d675ddf8d42440fb10f782114928fe352fce41f`. Some entries predate later edits.
Use that file only when investigating the original submission. The
receipts do not authenticate the new inventory, authorship or the proofs.

## Prerequisites
- **Lean 4.35.0** via `elan` (automatically selected by [`lean/lean-toolchain`](lean/lean-toolchain) = `leanprover/lean4:v4.35.0`; **zero external Lean packages / zero Mathlib download required**).
- **Python 3.12+** with `pytest` (exact oracle `scripts/attempt_all_12_angles.py` uses Python standard library only; `numpy` + `matplotlib` only for regenerating `paper/figures/*.png`).
- **Tectonic** (optional, only for recompiling `paper/main.tex` to PDF).
- **Independent Kernels** (optional, for repeating the 5-kernel audit: `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`).

## Step-by-Step Verification Commands

### 1. Build Zero-Mathlib Lean 4.35.0 Proofs (Strict Zero-Warning Mode)
```bash
cd lean
lake build --wfail
```
Expected: 17/17 Lake build jobs succeed with 0 errors and 0 warnings.

### 2. Verify Verbatim Zero-`Classical.choice` Axioms (`34/34` Theorems)
```bash
cd lean
lake env lean VerifyAxioms.lean
```
Expected: All 12 `Solution.A01`–`A12` and 12 `NonVacuity.nv01`–`nv12` print `[propext, Quot.sound]`; 6 of 10 `AdversarialTests` print `does not depend on any axioms` and 4 print `[propext, Quot.sound]`. Zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`.

### 3. Run Live 4/4 Negative Tamper Test
```bash
python scripts/test_tamper.py
```
Expected: All 4 probes (`sorry`, custom `axiom`, `native_decide`, statement drift) are actively rejected (`all_4_rejected=True`).

### 4. Run Independent Exact-Arithmetic 12-Angle Oracle & Full `pytest` Suite
```bash
python scripts/attempt_all_12_angles.py
python -m pytest tests/test_12_angles.py -v
```
Expected: 12/12 angles pass in ~0.02s; 15/15 pytest checks pass.

### 5. Run Multi-Kernel Audit (When Independent Kernels Are Installed)
```bash
python scripts/run_6kernels.py
```
Expected: 5/5 ABI-compatible kernels (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin` with strict `permitted_axioms = ["propext", "Quot.sound"]`) PASS across `Solution`, `NonVacuity`, and `AdversarialTests`.

### 6. Regenerate Publication Figures & Compile AMS-LaTeX Monograph
```bash
python scripts/generate_figures.py
cd paper && mkdir -p build && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
```
Expected: 10-page PDF with 0 errors, 0 overfull hboxes, 0 BibTeX warnings.

### 7. Verify SHA-256 Manifest, DigiCert RFC 3161 TSA & OpenTimestamps
```bash
sha256sum -c MANIFEST.sha256
openssl ts -reply -in CHECKSUMS.sha256.tsr -text
```
The current inventory should pass for every listed file. The timestamp commands below inspect the historical submission only.
