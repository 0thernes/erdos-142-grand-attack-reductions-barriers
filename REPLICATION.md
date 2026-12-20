# Replication Guide

## Archive comparison

On 2026-12-20 the two archive records below listed 1.0.0. The ZIP filenames name different tags. Both tags resolve to [7b65e09dde7ff9c34c52e5d8a5455aedfaed0ef6](https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers/tree/7b65e09dde7ff9c34c52e5d8a5455aedfaed0ef6). Each ZIP contains the same 63 file paths and file contents as that commit after removing its wrapper directory. The ZIP bytes differ. Both ZIP comments contain the full commit ID.

| DOI | Tag in ZIP name | SHA-256 of the downloaded ZIP |
|---|---|---|
| [10.5281/zenodo.25266875](https://doi.org/10.5281/zenodo.25266875) | [v1.1.0](https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers/releases/tag/v1.1.0) | 8925d9f4064bb27bc3bdb97125077f4b39dd9c680736046efc6d749fed98fab4 |
| [10.5281/zenodo.25266975](https://doi.org/10.5281/zenodo.25266975) | [v1.0.2](https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers/releases/tag/v1.0.2) | 4c272e5497afad26930fdb0574d6be523ae5f5c5244827c760785aef980fd376 |

Inside each ZIP the VERSION file and citation say 1.1.0. The old .zenodo.json says 1.0.0. [Zenodo gives the latter file precedence](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/). Main corrects the template for the cited source edition. Both existing deposits retain their own metadata. This comparison says nothing about a future release.

To reproduce the check, download each record's ZIP. Run sha256sum on it and compare the table. Use the following commands in a checkout containing both tags. Set ZIP to the path of one downloaded archive. The Python check rejects missing, duplicate or modified files and unexpected paths. It reads the ZIP without extracting it.

~~~sh
git rev-parse 'v1.1.0^{commit}' 'v1.0.2^{commit}'
python3 - "$ZIP" <<'PY'
import subprocess, sys, zipfile
revision = "7b65e09dde7ff9c34c52e5d8a5455aedfaed0ef6"
def git(*args):
    return subprocess.check_output(["git", *args])
with zipfile.ZipFile(sys.argv[1]) as z:
    if z.comment != revision.encode():
        raise SystemExit("Unexpected archive comment")
    paths = git("ls-tree", "-rz", "--name-only", revision).decode().rstrip("\0").split("\0")
    prefix = z.namelist()[0].split("/")[0] + "/"
    expected = {prefix + p for p in paths}
    names = [s for s in z.namelist() if not s.endswith("/")]
    if len(names) != len(expected) or set(names) != expected:
        raise SystemExit("Archive path mismatch")
    for p in paths:
        if z.read(prefix + p) != git("show", revision + ":" + p):
            raise SystemExit("Archive bytes differ for " + p)
    print("Matched", len(paths), "files")
PY
~~~

## Verification on main

Run these commands from the repository root with Git, Python 3.11 or later and the pinned Lean toolchain.

~~~sh
(cd lean && lake build --wfail)
python3 -B -O scripts/check_edition.py
~~~

The script checks tracked Git bytes against MANIFEST.sha256, the edition fields, the 34 reports requested by VerifyAxioms and 5 additional comparator targets. It requires the reviewed declaration names in order and accepts only propext and Quot.sound. The sandboxed comparator has the separate task of checking the challenge statements against the solutions. Neither test assesses originality or the interpretation in the paper. A checksum alone cannot authenticate the author.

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

## Order of operations

Check the manifest first. Use a separate disposable checkout for regeneration. The oracle and tamper scripts write tracked JSON reports, so an inventory mismatch after regeneration can reflect new run data. Begin each command block at the repository root. Record unavailable or incompatible tools separately. Multiple execution modes can share an implementation or an export.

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
The build must finish with no warnings or errors. The job count depends on the build graph.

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
Check each of the twelve oracle cases and all fifteen tests.

### 5. Run Multi-Kernel Audit (When Checkers Are Installed)
```bash
python scripts/run_6kernels.py
```
Compare the per-tool results with the historical log. Report every failure and incompatible tool.

### 6. Regenerate Publication Figures & Compile AMS-LaTeX Monograph
```bash
python scripts/generate_figures.py
cd paper && mkdir -p build && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
```
Expected: 10-page PDF with 0 errors, 0 overfull hboxes, 0 BibTeX warnings.

### 7. Inspect the historical timestamp response
```bash
openssl ts -reply -in CHECKSUMS.sha256.tsr -text
```
Reading a timestamp response displays its contents. Verifying it requires a trusted chain and the original CHECKSUMS.sha256 file.
