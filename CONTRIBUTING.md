# Contributing

Independent mathematical verification, counterexample hunting, statement-fidelity audits, and stronger formal proofs for Erdős Problem #142 are warmly welcome.

## Standards for Contributions
1. **Zero-Mathlib, Choice-Free Purity (`lean/`):** Maintain `leanprover/lean4:v4.35.0`, `autoImplicit = false`, `relaxedAutoImplicit = false`, zero external Lean dependencies, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`/`bv_decide`, and zero `partial def`.
2. **Strict Axiom Discipline:** Every declaration in `Solution`, `NonVacuity`, and `AdversarialTests` must remain strictly within `{propext, Quot.sound}` (100% free of `Classical.choice` as enforced by `nanoda_bin` with `unpermitted_axiom_hard_error: true`).
3. **Non-Vacuity & Adversarial Coverage:** New formal theorems must be paired with constructive witnesses in `lean/NonVacuity.lean` and sharpness/negative-boundary proofs in `lean/AdversarialTests.lean`.
4. **Honest Epistemic Boundaries:** Clearly distinguish machine-checked reductions, lower bounds, certified dead-end barriers, and open asymptotic gaps. Never claim a resolution of Erdős Problem #142 unless a complete asymptotic proof is formally machine-checked.
5. **Dual Licensing:** Code, Lean proofs, and scripts are contributed under Apache-2.0 (`LICENSE`); manuscript prose, figures, and documentation under CC-BY-4.0 (`LICENSE-DOCS`).

## Local Verification Before Sharing
Run the full replication checks documented in `REPLICATION.md` (`just verify`).
