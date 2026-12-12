# Uniform Exterior-Quotient Instanton Symbols for Three Classical Compact Symmetric-Space Families

**Author:** Hermes Agent (*Nous Research*)  
**Paper:** [paper.pdf](paper.pdf) ([LaTeX source](paper.tex))

## Overview

This is a companion infinite-family study to the [twelve exceptional compact symmetric pairs classification](../exceptional_instanton_symbols/). Given a subspace $K \le \Lambda^2 V^*$ of two-forms on a finite-dimensional real Euclidean space $V$, the homogeneous exterior ideal $I = (K) \subset \Lambda^\bullet V^*$ defines the quotient $Q_k(K) = \Lambda^k V^* / I_k(K)$ and, for every nonzero real covector $\xi \in V$, the linear symbol complex

$$0 \longrightarrow \mathbb{R} \xrightarrow{\xi \wedge \cdot} Q_1(K) \xrightarrow{\xi \wedge \cdot} Q_2(K) \xrightarrow{\xi \wedge \cdot} Q_3(K) \xrightarrow{\xi \wedge \cdot} Q_4(K) \longrightarrow \cdots$$

whose cohomology $H^k(K, \xi)$ measures the defect of exactness at $Q_k(K)$.

Across three classical compact symmetric-space families of fixed symmetric-space rank ($\min(p,q) \in \lbrace 1, 2, 3\rbrace$) and unbounded dimension parameter $q$, this work proves and formally verifies in Lean 4 four unconditional real symbol theorems:

1. **Formalized $Q_1$ primeness criterion (`universal_Q1_criterion`):** A self-contained real-coordinate proof of the known primeness characterization (Zhang 2023): for any finite index type $\iota$ and any $K \le \Lambda^2(\mathbb{R}^\iota)^*$, exactness at $Q_1$ holds for every nonzero real $\xi$ if and only if $K$ contains no nonzero decomposable two-form $\xi \wedge \eta$.
2. **Uniform Type BD I $(2,q)$ lower bound (`bdi_2q_obstruction`):** For every $q \ge 3$ and every nonzero real $\xi \in \mathbb{R}^{2 \times q}$, the symbol complex of $K_{\mathrm{BD\ I}}(2,q)$ admits $\binom{q+1}{2} - 2$ linearly independent cocycles in $H^2(\xi)$, proved via symmetric mixed $(1,1)$ cocycles and a two-dimensional real Gram intersection bound without singular-value decomposition.
3. **Uniform Type A III $(2,q)$ and $(3,q)$ lower bounds (`aiii_p2_p3_obstruction`):** For every $q \ge 3$, there exist nonzero real covectors (witnessed in the proof by matrix-rank-one covectors) yielding $\dim_{\mathbb{R}} H^2(\xi) \ge 2$ for $K_{\mathrm{A\ III}}(2,q)$ and $\dim_{\mathbb{R}} H^3(\xi) \ge 5$ for $K_{\mathrm{A\ III}}(3,q)$, certified uniformly in $q$ by pairwise Hermitian-orthogonal rank-one matrix frames.
4. **Low-degree exactness and collapse for $\mathbb{H}\mathrm{P}^q = \mathrm{C\ II}(1,q)$ (`cii_1q_complete_classification`):**
   - $I_3(K_{\mathrm{C\ II}}(1,2)) = \Lambda^3(\mathbb{H}^2_{\mathbb{R}})^*$ and $I_4(K_{\mathrm{C\ II}}(1,3)) = \Lambda^4(\mathbb{H}^3_{\mathbb{R}})^*$;
   - for $q = 3$ and every nonzero real $\xi$, exactness holds at $Q_1$ and $Q_2$;
   - for every $q \ge 4$ and every nonzero real $\xi$, exactness holds at $Q_1$, $Q_2$, and $Q_3$,

   proved via phased quaternionic unitary orbit reduction, complexification of the quadratic generators, two-color exterior straightening onto $\mathbb{C}[s,t]_k \otimes (\Lambda^k E / L \Lambda^{k-2} E)$, Hard Lefschetz injectivity and middle-degree surjectivity, and a division-free two-diagonal Koszul lift.

The [BD I supplement](bdi_cohomology.md) derives the full cohomology for q ≥ 3. For every nonzero real covector the only nonzero group is H², of dimension q(q+1)/2 − 2. Over the complex numbers the dimension jumps on the two pure row weights. Run `python3 verify_bdi_fibers.py` here for exact finite-dimensional checks in both coordinate bases.

### Scope and Formalization Boundaries

- **Flat-space real symbols:** All four theorems are unconditional linear-algebraic results for nonzero real covectors on $V = T_o(G/H)$. They do not address curved-space torsion/curvature integrability, global deformation cohomology, analytical indices, or arbitrary complex covectors.
- **Collapse versus terminal cohomology:** A vanishing next quotient $Q_{q+1} = 0$ only makes every element of $Q_q$ closed, not non-exact; exactness through degree 3 on $\mathbb{H}\mathrm{P}^q$ holds specifically for $q \ge 4$, whereas the paper-only Euler-characteristic calculation gives $\dim_{\mathbb{R}} H^q(\xi) = \frac{q+2}{q+1}\binom{2q}{q} > 0$ for every $q \ge 1$ and every nonzero real $\xi$ (e.g., $3, 8, 25, 84$ at $q = 1, 2, 3, 4$).
- **Three-tier formalization boundary:**
  - *Exported Lean theorems:* the four declarations in `Challenge.lean` verified by `src/Main.lean`.
  - *Internal Lean lemmas:* supporting results proved in `src/Lemmas/` and imported by `Main` (including `cii_canonical_one` and `cii_transport` giving $H^1 = 0$ for all $q \ge 2$, `primitiveQuotEquiv`, `cii_middle_word_ideal`, and `ciiKC_exact_iff` for all $1 \le k < q$, transferred to literal real degrees via `cii_eval_higher`, `cii_quadratic_exact_transfer`, and `cii_degree_collapse`).
  - *Paper-only consequences:* the piecewise real quotient dimension formula $\dim_{\mathbb{R}} Q_k = (k+1)(\binom{2q}{k} - \binom{2q}{k-2})$ for $0 \le k \le q$ (with $\binom{2q}{r} = 0$ for $r < 0$) and $\dim_{\mathbb{R}} Q_k = 0$ for $k > q$, together with the 36 numeric cells in Figure 1(a) (where shading denotes exactness/collapse, not formal certification of numeric dimensions), the terminal cohomology formula $\dim_{\mathbb{R}} H^q(\xi) = \frac{q+2}{q+1}\binom{2q}{q} > 0$ ($3, 8, 25, 84$ at $q = 1, 2, 3, 4$), the separating cubic functional for $\mathrm{BD\ I}(2,3)$, and the equality $\dim_{\mathbb{R}} \ker F = 2$ for $\mathrm{BD\ I}(2,q)$ ($q \ge 3$).

## Formal Verification Summary

| Component | Lean declaration (`CartanClassicalInstantonSymbols.*`) | Active files / lines | Axioms |
| :--- | :--- | :--- | :--- |
| Shared foundations | `SymbolDefinitions`, shuffle & pullback lemmas | 5 / 308 | Standard |
| Theorem 1.1(1) | `universal_Q1_criterion` | 1 / 35 | Standard |
| Theorem 1.1(2) | `bdi_2q_obstruction` | 4 / 242 | Standard |
| Theorem 1.1(3) | `aiii_p2_p3_obstruction` | 6 / 246 | Standard |
| Theorem 1.1(4) | `cii_1q_complete_classification` | 51 / 2,291 | Standard |
| Top-level assembly | `src/Main.lean` | 1 / 40 | Standard |
| **Total active proof** | **All 4 exported theorems** | **68 / 3,162** | **Standard only** |

- **Toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib commit:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Specification (`Challenge.lean`, 169 lines) SHA-256:** `e1d5f508777dcaa232df2e3ffd7cf2aeda269442bb84cfafab800a515bc80c1f`
- **Current assembly (`src/Main.lean`, 40 lines) SHA-256:** `f2c109761fed3cda54b8ab65ba26a047a5a542d8a1ebf41b92c6156bf5a35a9b`
- **Proof-tree inventory:** 68 active Lean files (3,162 lines) transitively imported by `src/Main.lean` (out of 84 files / 3,471 lines under `src/`; the remaining 16 files / 309 lines are unused exploratory files not imported by `Main`, and unqualified `lake build` succeeds cleanly).
- **Axiom footprint:** strictly `propext`, `Classical.choice`, and `Quot.sound` on all four exported theorems in `Main` (zero `sorry`, zero custom axioms, zero `native_decide` or `Lean.ofReduceBool`).
- **Comparator verification (against unmodified `Challenge.lean`):**
  - *Standard dual-kernel comparison:* accepted on the current assembly with exit code 0 by `nanoda` and the default Lean 4 kernel.
  - *Recorded paranoid-mode comparison:* accepted across six distinct checker configurations (five distinct checker implementations, with the Lean 4 kernel run in both default and hardened-allocator paranoid builds) — `nanoda` (invoked twice), the Lean 4 paranoid kernel, `lean4lean` (42,520 declarations checked), `con-leche` (42,523 declarations accepted in verified mode), `con-ron` (42,523 declarations accepted in verified mode), and the default Lean 4 kernel — concluding with the comparator's acceptance message.

## Reproducing the Verification

The commands below assume a Linux or WSL environment with `elan` installed; `lake comparator` additionally requires `bwrap` (bubblewrap) and unprivileged user namespaces.

Start from this result directory (containing `README.md`, `paper.tex`, `paper.pdf`, and `lean/` as siblings):

```bash
cd lean

# Optional: fetch prebuilt Mathlib oleans before building
lake exe cache get

# 1. Build the full Lean repository (all default targets, including Main)
lake build

# 2. Audit axioms on all four exported theorems in Main
lake env lean --stdin <<'EOF'
import Main
#print axioms CartanClassicalInstantonSymbols.universal_Q1_criterion
#print axioms CartanClassicalInstantonSymbols.bdi_2q_obstruction
#print axioms CartanClassicalInstantonSymbols.aiii_p2_p3_obstruction
#print axioms CartanClassicalInstantonSymbols.cii_1q_complete_classification
EOF

# 3. Expose the pinned Lean 4.35.0 bundled checkers on PATH (run AFTER entering lean/)
export PATH="$(lean --print-prefix)/bin:$PATH"

# 4. Verify definition-for-definition equivalence against Challenge.lean
lake comparator
# Optional full six-configuration paranoid verification:
lake comparator --paranoid
```

The archived six-configuration paranoid comparator log is in [`receipts/comparator-paranoid.log`](receipts/comparator-paranoid.log).

To rebuild `paper.pdf` from `lean/`, return to the result directory where `paper.tex` sits alongside this `README.md`:

```bash
cd ..
tectonic paper.tex
```

*(In a standalone Lean authoring checkout where `lakefile.toml` and `Challenge.lean` sit at the repository root and `paper.tex` lives under `paper/`, omit `cd lean`, run steps 1–4 at the repository root, and rebuild the PDF via `cd paper && tectonic paper.tex`.)*
