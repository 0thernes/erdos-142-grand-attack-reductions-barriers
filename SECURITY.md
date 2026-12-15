# Security Policy

## Scope
This repository contains pure mathematical formalizations (Lean 4.35.0), local exact-arithmetic Python verification scripts, and LaTeX source files. It does not run a network service, process user credentials, or collect personal data.

## Threat Model for Formal Mathematical Artifacts
The primary integrity risks for a formal verification repository are:
1. **Unverified axioms / proof smuggling** (`sorry`, custom `axiom`, `native_decide`, `bv_decide`, `Classical.choice` leakage, `unsafe`, `implemented_by`, `autoImplicit` vacuity). Mitigated by `VerifyAxioms.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, static hygiene tests in `tests/test_12_angles.py`, live 4/4 tamper probes (`scripts/test_tamper.py`), and independent 5-kernel verification (`nanoda_bin` enforcing `permitted_axioms = ["propext", "Quot.sound"]` with `unpermitted_axiom_hard_error = true`).
2. **Statement-vs-prose mismatch (formalization loopholes).** Mitigated by `Challenge.lean` separation (138 lines), `STATEMENT_FIDELITY.md`, and independent exact-arithmetic Python cross-checks.
3. **Artifact tampering after publication.** Mitigated by `CHECKSUMS.sha256`, DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`), 3-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), and GitHub SLSA Build Provenance attestations.

## Reporting a Vulnerability or Soundness Defect
If you find a soundness flaw, formalization loophole, checksum mismatch, or script security issue, please report it directly to:
- **Email:** `0_0@0thernes.art`
- **Maintainer:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)

Soundness bugs and formalization loopholes are treated as highest-priority defects and will be publicly disclosed in `CHANGELOG.md` and `LIMITATIONS.md` once verified.
