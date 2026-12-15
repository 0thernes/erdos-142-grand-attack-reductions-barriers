# Limitations, Open Boundaries, and Complete R7 10-Class Diagnostic Audit

## 1. Honest Mathematical Boundary
**Erdős Problem #142 remains OPEN for all $k \ge 3$.**
- Our theorems `Solution.A01`–`Solution.A12` formalize exact quantitative reductions, lower-bound geometric compression, additive energy sharpening, and four certified dead-end barriers — NOT an asymptotic formula for $r_k(N)$.
- In particular, closing the $k=3$ exponent chasm ($\theta = 1/9 \to 1/2$), crossing $r_4(N) = o(N/\log N)$, and removing double-logarithmic loss for $k \ge 5$ remain major open research problems in additive combinatorics.

## 2. Complete R7 10-Class Diagnostic Audit
Every vulnerability, mathematical barrier, and tooling boundary discovered during this campaign is explicitly classified under Build Standard v1.2.0 R7:

| R7 Class | Finding | Concrete Evidence & Status |
|---|---|---|
| **bug** | (1) Lean 4.35.0 `simp` on `(0 : Int) ≤ 0` introduced `Classical.choice` into `cauchy_schwarz_int`; (2) Lean 4.35.0 `native_decide` emits `<decl>._native.native_decide.ax_*` instead of `Lean.ofReduceBool`. | **FIXED:** Replaced `simp` base case with `Int.le_refl 0` (all 34/34 theorems now strictly 0-choice in `[propext, Quot.sound]`); generalized `scripts/test_tamper.py` to reject ANY axiom outside `[propext, Quot.sound]`. |
| **error** | Naive base-$p$ digit projections $\mathbb{Z} \hookrightarrow \mathbb{F}_p^n$ falsely claim to preserve 3-APs. | **REFUTED (`A10`):** $(p-1, p, p+1)$ destroys digit-1 3-AP mod $p$ for every $p \ge 3$. |
| **issue** | Local `lean4lean.exe` binary embeds `4.35.0-nightly-2026-09-06` and fails with `incompatible header` on Release `v4.35.0` `Init/Prelude.olean` before checking project code. | **OPEN TOOLCHAIN ISSUE (DISCLOSED):** Documented transparently in `data/six_kernel_audit.json`, `README.md`, and Table 3 of `paper/main.tex`; 5/5 ABI-compatible independent kernels (`lean`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`) PASSED across all 34 theorems. |
| **problem** | Asymptotic formula for $r_k(N)$ ($k \ge 3$, Erdős #142) and $r_k(N) = o(N/\log N)$ (Erdős #3). | **OPEN FRONTIER:** Exact missing exponents isolated in Table 1 of `paper/main.tex`. |
| **concern** | Any constant-factor density-boost sifting argument hits the Faulhaber wall $\theta \le 1/(q+1)$ ($1/3 < 1/2$ even at $q=2$). | **PROVED (`A01`):** Reaching Behrend's $\theta=1/2$ requires BOTH $q \le 2$ AND power-law density jumps. |
| **dilemma** | Restricting digits to $< (p+1)/2$ removes base-$p$ carries cleanly, but forces exponential density loss $\le (2/3)^n = N^{-\log_p(3/2)}$. | **PROVED (`A10`):** Quantifies why Ellenberg–Gijswijt slice-rank does not transfer directly to $\mathbb{Z}$. |
| **conflict** | Behrend's lower bound $N\exp(-c\sqrt{\log N})$ and any polynomial Triangle Removal Lemma $\delta(\varepsilon) \ge c\varepsilon^K$ are mutually inconsistent. | **PROVED (`A09`):** Exact Ruzsa–Szemerédi tripartite reduction (`|E|=3N|A|`, `#Tri=N|A|`, `del >= N|A|`). |
| **gap** | Massive upper-vs-lower asymptotic chasms: $k=3$ ($1/9$ vs $1/2$), $k=4$ ($(\log N)^{-c}$ vs $o(N/\log N)$), $k\ge 5$ ($\exp(-(\log\log N)^{c_k})$ vs Rankin). | **MAPPED (`A01`–`A04`):** Exact bridges and razor-edge harmonic thresholds formally proved. |
| **hole** | Convex LP1 and Level-2 Lasserre/SoS SDP relaxations cannot beat constant density $\Omega(N)$. | **PROVED (`A06`, `A07`):** Universal exact proofs $\mathrm{LP}_1 = \frac{k-1}{k}p$ and $\mathrm{L}_2(H_k(N))/N \ge \frac{k-2}{k-1}$ for all $k \ge 3, N \ge 1$. |
| **blindspot** | Fourier ($U^2$) norms miss quadratic phase structure by $4^n\times$; hypergraph containers are circular for deterministic extremal $r_k(N)$ bounds. | **PROVED (`A02`, `A11`):** All-$n$ Bent $\mathbb{F}_2^{2n}$ separation and exact container extremal ceiling. |

## 3. Peer Review & External Publication Status
- This monograph is an **un-refereed preprint**. No journal submission, peer review, or endorsement is claimed.
- **No fabricated identifiers:** A Zenodo DOI is NOT listed until minted externally; the live Software Heritage SWHID is recorded only after live snapshot archival completes.

## 4. AI-Assistance Disclosure
AI coding and formalization assistants (Google Antigravity) were used under the direction of Alexander Stephen Donahue to draft Lean 4.35.0 proof scripts, exact-arithmetic Python oracles, matplotlib figures, and LaTeX prose. Every mathematical claim, Lean proof term, choice-free axiom audit, multi-kernel verification run, tamper test, and numerical table was deterministically verified via five independent Lean 4.35.0 kernels and exact integer/rational Python scripts.
