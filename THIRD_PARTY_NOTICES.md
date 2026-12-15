# Third-Party Notices

This repository depends on **zero external Lean libraries** (no Mathlib, no Batteries, no Aesop) and uses only standard Lean 4.35.0 core (`Init`) plus standard open-source verification and typesetting tools:

1. **Lean 4 (`v4.35.0`)** — Apache License 2.0 (`https://github.com/leanprover/lean4`).
2. **Independent Lean Kernels (external verifier binaries used during multi-kernel audit):**
   - `leanchecker` / `leanchecker-paranoid` — Apache License 2.0 (`https://github.com/leanprover/lean4checker`).
   - `lean4export` — Apache License 2.0 (`https://github.com/leanprover/lean4export`).
   - `con-leche` / `con-ron` — Independent Lean 4 kernel verifiers on exported environments.
   - `nanoda_bin` — Rust independent Lean 4 kernel (`https://github.com/ammkrn/nanoda_lib`).
   - `lean4lean` — Lean-in-Lean typechecker (`https://github.com/digama0/lean4lean`; note local nightly-ABI mismatch documented in `LIMITATIONS.md`).
3. **Python Scientific & Testing Stack (optional for figures/pytest; oracle runs on Python 3 stdlib):**
   - Python 3 (`PSF License`), `pytest` (`MIT`), `numpy` (`BSD-3-Clause`), `matplotlib` (`PSF-based`), `PyMuPDF` (`AGPL-3.0`, used offline only for visual page inspection during QA).
4. **Tectonic TeX Engine** — MIT License (`https://tectonic-typesetting.github.io/`), with standard TeX Live / AMS-LaTeX (`amsart`, `amsplain`, `booktabs`, `hyperref`) macros.
5. **Cryptographic Timestamping:** DigiCert RFC 3161 TSA (`timestamp.digicert.com`) and OpenTimestamps Bitcoin calendar protocol (`opentimestamps.org`).

All original Lean 4 code, scripts, tests, figures, and manuscript materials are copyright 2026 Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`).
