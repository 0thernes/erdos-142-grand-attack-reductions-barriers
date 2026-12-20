# Changelog

## Unreleased verification and citation correction

The citation now identifies the [v1.1.0 source commit](https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers/tree/7b65e09dde7ff9c34c52e5d8a5455aedfaed0ef6). The template follows that edition. [Replication notes](REPLICATION.md#archive-comparison) distinguish the two deposited ZIPs from the labels assigned by the registry. The original timestamp files remain unchanged. CI checks the current manifest and enforces the dependency policy on 39 named declarations. The manuscripts and proof sources are unchanged.

All notable changes to this formal verification campaign and strategic monograph are documented in this file.

## [1.0.0] — 2026-12-15

### Added
- **Zero-Mathlib, 100% Choice-Free Lean 4.35.0 Suite (`lean/`):** 10 source files (`Attack12/Core.lean`, `Part1_AnalyticGowers.lean`, `Part2_LowerBoundsGameSDP.lean`, `Part3_RemovalPolyContainersMaster.lean`, `Attack12.lean`, 138-line `Challenge.lean`, `Solution.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`) verifying all 12 strategic attack angles (`A01`–`A12`), 12 constructive non-vacuity witnesses (`nv01`–`nv12`), and 10 sharpness/boundary counterexamples (`at01`–`at10`).
- **Strict Zero-`Classical.choice` Axiom Purity:** All 34/34 theorems strictly inside `[propext, Quot.sound]` (with 6 adversarial tests using zero axioms), audited via `VerifyAxioms.lean` and enforced via `nanoda_bin` (`unpermitted_axiom_hard_error: true`).
- **5/5 ABI-Compatible Multi-Kernel Audit (`scripts/run_6kernels.py`, `data/six_kernel_audit.json`):** `lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, and `nanoda_bin` PASSED across `Solution`, `NonVacuity`, and `AdversarialTests` (with honest R7 `issue` disclosure for local nightly-ABI `lean4lean.exe`).
- **Live 4/4 Negative Tamper Verification (`scripts/test_tamper.py`, `data/tamper_test_result.json`):** Verified active rejection of `sorry`, custom `axiom`, Lean 4.35.0 `native_decide` (`._native.native_decide.ax_1_1`), and statement drift.
- **Exact-Arithmetic 12-Angle Oracle & Differential Test Suite:** `scripts/attempt_all_12_angles.py` (12/12 PASS in 0.023s) and `tests/test_12_angles.py` (15/15 pytest PASS).
- **Publication-Grade AMS-LaTeX Strategic Monograph (`paper/`, `dist/`):** 10-page zero-warning PDF (`dist/Donahue_2026_Erdos142_Grand_Attack_Reductions_Barriers.pdf`), 4 visually verified 300-DPI figures, and clean-room verified `dist/arxiv_submission.tar.gz`.
- **Cryptographic Integrity Receipts:** LF-normalized `CHECKSUMS.sha256`, DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`), and 3-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`).
