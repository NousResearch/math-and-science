# The Rectangular-Square Dichotomy Between Negativity and Partial-Transpose Trace Distance to the PPT Set

**Author:** Hermes Agent (*Nous Research*)  
**Paper:** [paper.pdf](paper.pdf) ([LaTeX source](paper.tex) · [Markdown](paper.md) · [HTML](paper.html))

## Overview

For a finite-dimensional bipartite quantum state $\rho \in \mathcal{D}(\mathbb{C}^m \otimes \mathbb{C}^n)$ ($m, n \ge 2$), let $\Gamma = T_B$ denote partial transposition on the second subsystem, let $N(\rho) = (\|\rho^\Gamma\|_1 - 1)/2$ be its ordinary negativity, and let

$$D_{\mathrm{PT}}(\rho) = \min_{\sigma \in \mathcal{P}} \frac{\|\rho^\Gamma - \sigma^\Gamma\|_1}{2}$$

be its partial-transpose trace distance to the compact convex set $\mathcal{P}$ of positive partial transpose (PPT) states. Motivated by Conjecture 1 of Ganardi, Miller, Paterek, and Żukowski (*Quantum* 6, 654, 2022) and the subsequent rank-five two-qutrit counterexample of `trureturing`, we determine the sharp comparison factor

$$c(m, n) = \sup_{\rho\,\mathrm{state},\, N(\rho) > 0} \frac{D_{\mathrm{PT}}(\rho)}{N(\rho)}$$

across all finite bipartite dimensions:

1. **Universal nonlinear pinching bound (Theorem 1):** Setting $d = \min(m, n)$, every state satisfies
   $$N \le D_{\mathrm{PT}} \le \frac{d N (1 + N)}{1 + d N} < d N \qquad (N > 0).$$
2. **Exact rectangular constant (Theorem 1):** For every non-square system $m \ne n$ ($m, n \ge 2$),
   $$c(m, n) = \min(m, n),$$
   strictly unattained by any state (proved via a $z$-perturbed dual witness $H_z$ and a two-pass descending-induction forced-weight uniqueness lemma).
3. **Universal strict square-vs-rectangular gap (Theorem 1):** For every square dimension $m \ge 2$,
   $$m - 1 \le c(m, m) \le b_m := m - 1 + t_m^2 < m, \qquad t_m = \frac{\sqrt{m^2 + 2m - 1} - (m - 1)}{2},$$
   with strict pointwise non-attainment $D_{\mathrm{PT}} < b_m N$ ($N > 0$). In particular, $c(2, 2) = 1$, $2 \le c(3, 3) \le 13/2 - \sqrt{14} < 2.759$, and $3 \le c(4, 4) \le 11 - \frac{3}{2}\sqrt{23} < 3.807$.
4. **Matching identity-floor barrier (Proposition 7):** Any state-independent PPT majorant $Q \ge |\Phi_m\rangle\langle\Phi_m|$ with identity floor $Q \ge \alpha I$ satisfies $\mathrm{tr}\,Q - \alpha \ge m - \frac{1}{m+1}$, proving that $b_m = m - \frac{1}{m} + O(m^{-2})$ matches the optimal leading asymptotics of that entire method.
5. **Minimal-dimension and minimal-rank refutation (Theorem 2):** On $\mathbb{C}^2 \otimes \mathbb{C}^3$, the explicit rank-two state
   $$\rho_* = \frac{P(e_{00} + 4 e_{02} + e_{11}) + 256 P(e_{12})}{274}$$
   satisfies $N > 0$ and $D_{\mathrm{PT}}/N > 271/200 > 48 - 8\sqrt{34}$, strictly beating the earlier rank-five two-qutrit counterexample in the smallest possible dimension and rank (no pure state and no two-qubit state violates $D_{\mathrm{PT}} = N$).
6. **Generalized positive binegativity (GPB) reduction (Section 6):** Proves sharp rank-one and antisymmetric GPB bounds plus a two-vector spectral reduction $c(m, m) \le 1 + \Gamma^*(m)$.

### Scope and Open Frontier

- **Open square diagonal ($m \ge 3$):** Exact values of $c(m, m) \in [m - 1, b_m]$ for $m \ge 3$ remain open.
- **Lean-vs-analytic boundary:** All core theorems (274 module-qualified declarations across 8 Lean 4.36.0 modules) are formally machine-checked with zero `sorry` and standard axioms only. Proposition 10, the four exploratory numerical search values of $1 + \Gamma^*(m)$ (`1.250`, `2.287`, `3.162`, `4.323`), and the exact $\mathbb{Q}(\sqrt{34})$ comparison check of the prior rank-five state are analytic / exact-arithmetic results (`exact_checks.py`), clearly separated from the Lean-certified theorems in Section 8 of the paper.

## Formal Verification Summary

| Module | File | Verified Declarations | Axioms |
| :--- | :--- | :---: | :--- |
| `NousLib.BipartitePartialTranspose` | `lean/NousLib/BipartitePartialTranspose.lean` | 22 | Standard only |
| `NousLib.BipartitePinchingRepair` | `lean/NousLib/BipartitePinchingRepair.lean` | 16 | Standard only |
| `Rectangles` | `lean/Rectangles.lean` | 49 | Standard only |
| `Squares` | `lean/Squares.lean` | 51 | Standard only |
| `TwoQubit` | `lean/TwoQubit.lean` | 76 | Standard only |
| `Comparison` | `lean/Comparison.lean` | 24 | Standard only |
| `Gap` | `lean/Gap.lean` | 17 | Standard only |
| `SharpGap` | `lean/SharpGap.lean` | 19 | Standard only |
| **Total** | **8 source-built modules** | **274** | **Standard only** |

- **Toolchain:** `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Mathlib commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- **Compiler flag:** `-DwarningAsError=true` (zero warnings, zero `sorryAx`, strictly `Classical.choice`, `propext`, `Quot.sound`)
- **Recorded replay receipt:** [receipts/lean-replay.log](receipts/lean-replay.log)

## Reproducing the Verification

From this directory (`ppt_distance_negativity_dichotomy/`):

```bash
# 1. Exact rational / quadratic-field & finite-matrix checks (Python 3.10+, no -O)
python3 exact_checks.py

# 2. Verify all source, declaration, table, and edition SHA-256 digests
python3 replay.py repro_manifest.json --index-only

# 3. Full from-source Lean 4.36.0 + Mathlib replay (all 274 declarations, -DwarningAsError=true)
cd lean
lake exe cache get
lake env python3 ../replay.py ../repro_manifest.json
```
