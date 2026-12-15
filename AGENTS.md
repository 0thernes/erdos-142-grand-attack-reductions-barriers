# AGENTS.md — Strategic Reductions, Barriers, and Proof Frontier for Erdős Problem #142

## Project
Zero-Mathlib, **100% choice-free (`[propext, Quot.sound]` only)** Lean 4.35.0 formalization of 12 strategic attack angles (`A01`–`A12`, 34 theorems total including 12 non-vacuity witnesses and 10 adversarial sharpness proofs), audited across 5/5 ABI-compatible independent C++ and Rust kernels (`lean`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`), paired with an exact-arithmetic Python oracle, 4/4 live tamper harness, 15/15 pytest suite, 4 300-DPI figures, and a 10-page AMS-LaTeX strategic monograph.

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, `Independent Researcher, Spokane, Washington, USA`)
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **Epistemic Status:** Preprint — not peer reviewed. **Erdős Problem #142 remains OPEN.**

## Commands
- Build Lean 4 proof suite: `cd lean && lake build`
- Audit verbatim axioms: `cd lean && lake env lean VerifyAxioms.lean`
- Run multi-kernel audit (`Solution`, `NonVacuity`, `AdversarialTests`): `python scripts/run_6kernels.py`
- Run live negative tamper test: `python scripts/test_tamper.py`
- Run independent Python 12-angle oracle: `python scripts/attempt_all_12_angles.py`
- Run pytest verification suite: `python -m pytest tests/test_12_angles.py -v`
- Generate 4 publication figures: `python scripts/generate_figures.py`
- Build AMS-LaTeX monograph PDF: `cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates`

## Hard Rules (Build Standard v1.2.0 R1–R8)
- R1–R3: Zero friction; no branch protection, no git hooks, informational CI only, direct to `main`.
- R4: No Copilot instructions, PR templates, or Dependabot auto-PRs.
- R5–R6: Lean single-person rigor; never fabricate numbers, citations, axioms, DOIs, SWHIDs, or test runs.
- R7: Classify every finding as one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- R8: Owner instruction → Hard Rules R1–R8 → Build Standard / Playbook v1.3 → ecosystem conventions.
