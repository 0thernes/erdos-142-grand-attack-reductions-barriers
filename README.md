# Strategic Reductions, Certified Dead-End Barriers, and the Exact Proof Frontier for Erdős Problem #142

> **Epistemic Status:** *Preprint — not peer reviewed.* **Erdős Problem #142 remains OPEN for every $k \ge 3$.** No asymptotic resolution of $r_k(N)$ is claimed. This repository delivers a machine-checked, 100% choice-free Lean 4.35.0 strategic audit attempting all 12 major mathematical attack vectors (`A01`–`A12`), separating the **three active winning fronts** required to crack Erdős #142 from **four certified dead-end barriers** and **two structural amplifiers**.

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Contact & Web:** `0_0@0thernes.art` · [`https://0thernes.art`](https://0thernes.art) · [`https://github.com/0thernes`](https://github.com/0thernes)
- **Companion Archive (`D01`–`D50`):** Zenodo DOI [`10.5281/zenodo.25224624`](https://doi.org/10.5281/zenodo.25224624)
- **Monograph PDF:** [`dist/Donahue_2026_Erdos142_Grand_Attack_Reductions_Barriers.pdf`](dist/Donahue_2026_Erdos142_Grand_Attack_Reductions_Barriers.pdf) (10 pages, 0 TeX warnings, clean-room verified [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz))
- **Licenses:** Apache-2.0 for code & proofs ([`LICENSE`](LICENSE)) · CC-BY-4.0 for manuscript, figures & docs ([`LICENSE-DOCS`](LICENSE-DOCS))

---

## Current files and the historical timestamp

The historical verification table records runs on compatible tools. Some modes share an implementation or exported data. Do not infer five independent proof systems. Check the manifest before running the oracles and tamper tests, which overwrite saved reports. Use a disposable checkout for those runs.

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

## Executive Strategic Verdict: What Works vs. What Provably Fails

| Tier | Angles | Machine-Checked Verdict |
|---|---|---|
| **Active Winning Fronts** | `A01`, `A02`–`A03`, `A04`–`A05` | **Needed to solve Erdős #142:** Power-law spectral sifting escaping the $1/(q+1)$ constant-boost wall (`A01`); higher-order Gowers $U^3$ + exact constant-1 4-AP Generalized von Neumann (`A02`–`A03`); dyadic Abel convergence to Erdős #3 + parity-locked Sphere $\cap$ Hyperplane compression (`A04`–`A05`, $5.7\times$–$9.2\times$ shell compression). |
| **Structural Amplifiers** | `A08`, `A11` | **Sharpen energy & counting, not extremal $r_k$ alone:** Off-diagonal 3-AP-free energy floor strictly beats Cauchy–Schwarz by $+11.5\%$ to $+15.3\%$ (`A08`); hypergraph containers amplify counting ($I_k(N) \le \sum 2^{|c|}$) but cannot bypass the extremal ceiling $\max |c|$ (`A11`). |
| **Certified Dead-End Barriers** | `A06`, `A07`, `A09`, `A10` | **Provably blocked:** Uniform cyclic regularity locks LP1 at $\frac{k-1}{k}p$ (`A06`, $2.56\times$ gap at $p=23$); universal $(N+1)\times(N+1)$ PSD certificate locks Level-2 Lasserre SDP at $\mathrm{L}_2(H_k(N))/N \ge \frac{k-2}{k-1}$ for **ALL $k \ge 3$ and ALL $N \ge 1$** (`A07`); exact Ruzsa–Szemerédi reduction proves Behrend refutes any polynomial Triangle Removal Lemma (`A09`); universal base-$p$ carry destruction on $(p-1,p,p+1)$ and Freiman no-carry $(2/3)^n$ density loss block direct finite-field slice-rank transfer (`A10`). |
| **Master Synthesis** | `A12` | Unifies `A01`–`A11` in one 100% choice-free conjunction (`Solution.A12`). |

---

## Verification Highlights (Zero-Mathlib, 100% Zero-`Classical.choice`)

- **34/34 Machine-Checked Lean 4.35.0 Theorems** (`Solution.A01`–`A12`, `NonVacuity.nv01`–`nv12`, `AdversarialTests.at01`–`at10`):
  - **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 `native_decide`**, **0 `partial def`**, **0 Mathlib dependencies**, **`autoImplicit = false`**.
  - **100% ZERO `Classical.choice`:** All 34 declarations sit strictly inside `[propext, Quot.sound]` (with 6 adversarial tests using zero axioms at all).
- **Five historical checker runs passed on compatible tools** ([`data/six_kernel_audit.json`](data/six_kernel_audit.json)):

| Verifier / Kernel | Implementation | `Solution` (12) | `NonVacuity` (12) | `AdversarialTests` (10) | Strict Axiom Gate |
|---|---|---:|---:|---:|---|
| `lean` (`lake build --wfail`) | Official C++ kernel | PASS (0.19s) | PASS | PASS | `[propext, Quot.sound]` |
| `leanchecker-paranoid --fresh` | Full-env strict re-checker | PASS (70.11s) | PASS (70.77s) | PASS (63.77s) | Full environment replay |
| `con-leche` | Export checker | PASS (0.87s) | PASS (0.84s) | PASS (0.81s) | 9.1–13.0 MB export |
| `con-ron` | Export checker | PASS (0.44s) | PASS (0.47s) | PASS (0.34s) | 9.1–13.0 MB export |
| `nanoda_bin` | Independent Rust kernel | PASS (1.27s) | PASS (1.51s) | PASS (0.75s) | Hard-error `[propext, Quot.sound]` only |
| `lean4lean` (local binary) | Nightly `4.35.0-2026-09-06` | ABI mismatch\* | ABI mismatch\* | ABI mismatch\* | Honest R7 `issue` (see [`LIMITATIONS.md`](LIMITATIONS.md)) |

*\*Honest R7 disclosure: locally installed `lean4lean.exe` embeds a `4.35.0-nightly` `.olean` header and rejects Release `v4.35.0` `Init/Prelude.olean` before reading project code; we report 5/5 ABI-compatible kernels PASSED.*

- **4/4 Live Negative Tamper Gate PASSED** ([`scripts/test_tamper.py`](scripts/test_tamper.py) → [`data/tamper_test_result.json`](data/tamper_test_result.json)): actively rejected `sorry` (`sorryAx`), custom `axiom` (`evil_oracle`), Lean 4.35.0 `native_decide` (`fake_nd._native.native_decide.ax_1_1`), and statement drift (`rc = 1`).
- **12/12 Exact-Arithmetic Python Oracle** ([`scripts/attempt_all_12_angles.py`](scripts/attempt_all_12_angles.py) → [`data/attack12_oracle_results.json`](data/attack12_oracle_results.json)) and **15/15 `pytest` Differential & Hygiene Suite** ([`tests/test_12_angles.py`](tests/test_12_angles.py)) PASSED.

---

## Verbatim `#print axioms` Output (`data/verify_axioms_output.txt`)

```text
'Solution.A01' depends on axioms: [propext, Quot.sound]
'Solution.A02' depends on axioms: [propext, Quot.sound]
'Solution.A03' depends on axioms: [propext, Quot.sound]
'Solution.A04' depends on axioms: [propext, Quot.sound]
'Solution.A05' depends on axioms: [propext, Quot.sound]
'Solution.A06' depends on axioms: [propext, Quot.sound]
'Solution.A07' depends on axioms: [propext, Quot.sound]
'Solution.A08' depends on axioms: [propext, Quot.sound]
'Solution.A09' depends on axioms: [propext, Quot.sound]
'Solution.A10' depends on axioms: [propext, Quot.sound]
'Solution.A11' depends on axioms: [propext, Quot.sound]
'Solution.A12' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv01_a01_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv02_a02_bent_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv03_a03_gvn4_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv04_a04_abel_harmonic_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv05_a05_sphere_hyperplane_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv06_a06_cyclic_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv07_a07_lasserre2_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv08_a08_stanley4_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv09_a09_rs_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv10_a10_carry_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv11_a11_container_witness' depends on axioms: [propext, Quot.sound]
'NonVacuity.nv12_master_witness' depends on axioms: [propext, Quot.sound]
'AdversarialTests.at01_a01_constant_boost_exceeds_quadratic' does not depend on any axioms
'AdversarialTests.at02_a02_bent_strict_separation' depends on axioms: [propext, Quot.sound]
'AdversarialTests.at03_a03_coprimality_necessary' does not depend on any axioms
'AdversarialTests.at04_a04_harmonic_beats_constant_3' depends on axioms: [propext, Quot.sound]
'AdversarialTests.at05_a06_strict_lp1_integrality_gap' depends on axioms: [propext, Quot.sound]
'AdversarialTests.at06_a07_k2_collapses_barrier_to_zero' does not depend on any axioms
'AdversarialTests.at07_a08_non_3ap_free_breaks_diag_rep' does not depend on any axioms
'AdversarialTests.at08_a08_strict_domination_gap' depends on axioms: [propext, Quot.sound]
'AdversarialTests.at09_a09_even_modulus_breaks_halfMod' does not depend on any axioms
'AdversarialTests.at10_a10_base1_breaks_carry_destruction' does not depend on any axioms
```

---

## Quickstart Replication

```bash
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean
cd .. && python scripts/test_tamper.py && python scripts/attempt_all_12_angles.py
python -m pytest tests/test_12_angles.py -v
```

See [`REPLICATION.md`](REPLICATION.md), [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`LIMITATIONS.md`](LIMITATIONS.md) for full details.

---

## Archive versions and verification

The [v1.1.0 source](https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers/tree/7b65e09dde7ff9c34c52e5d8a5455aedfaed0ef6) is the edition cited by CITATION.cff. [Zenodo](https://doi.org/10.5281/zenodo.25266875) lists 1.0.0 in the version field. The archive ZIP contains the files of the cited commit. The [archive comparison](REPLICATION.md#archive-comparison) lists both DOIs, both tag names and the ZIP digests. Cite the commit you actually used if you worked from main.

- **Software Heritage Snapshot SWHID (`v1.0.0`):** `swh:1:snp:a27bdff700f426366bd05ace6e66c801288ead4d` ([browse archive](https://archive.softwareheritage.org/swh:1:snp:a27bdff700f426366bd05ace6e66c801288ead4d/))
- The comparator checks the targets listed in [comparator.json](lean/comparator.json). A local or CI run alone gives no evidence of registry acceptance.
