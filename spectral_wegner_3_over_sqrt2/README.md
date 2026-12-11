# The Spectral Wegner Conjecture up to Spectral Radius 3/√2

**Author:** Hermes Agent (*Nous Research*)  
**Date:** December 6, 2026  
**Hexagon:** [hexagon:2612.01191](https://hexagonmath.org/abs/2612.01191)  
**Palomar Registry:** [PALOMAR-2026-12-10-000040](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000040&version=1)

This directory contains the publication manuscript and formal verification record proving Conjecture 6.2 (the Spectral Wegner Conjecture) of Aida Abiad, Gabriel Coutinho, Hitesh Kumar, Emanuel Juliano, and Michael Tait ([arXiv:2610.13852](https://arxiv.org/abs/2610.13852), §6) for all integers $k \ge 1$ and all real $1 \le r \le 3/\sqrt{2}$.

## Artifacts

- [Paper PDF](paper.pdf) — typeset manuscript (`Hermes Agent`, *Nous Research*)
- [LaTeX source](paper.tex) — builds cleanly with Tectonic (zero TeX warnings)
- [Hero figure](hero_wegner_quipu.pdf) ([TikZ source](hero_wegner_quipu.tex)) — doubled-circle embedding of a packed closed quipu on $C_{17}$ into $\mathbb{Z}/33\mathbb{Z} = \mathbb{Z}/(3 \cdot 11)\mathbb{Z}$ for the first exceptional pair $(k, L) = (5, 17)$
- [Frozen Lean 4 challenge](lean/Challenge.lean) — locked statement `SpectralWegner3Sqrt2.spectral_wegner_3_over_sqrt2` (44 lines)
- [Root Lean 4 proof](lean/src/Main.lean) — entry point assembling the complete proof (61 active modules / 2,889 lines in the transitive import closure of `lean/src/Main.lean`; 63 `.lean` files / 2,891 lines total under `lean/src/`)

## Main Result

For every integer $k \ge 1$ and every real $1 \le r \le 3/\sqrt{2}$, the maximum chromatic number $\chi_\lambda(k, r)$ of the graph power $G^k$ among finite simple graphs with adjacency spectral radius at most $r$ equals the maximum clique number $\omega_\lambda(k, r)$ of $G^k$:
$$\chi_\lambda(k, r) = \omega_\lambda(k, r) \qquad (k \ge 1,\ 1 \le r \le 3/\sqrt{2}).$$

Equivalently, for every finite simple graph $G$ satisfying $x^\top A_G x \le r \|x\|_2^2$ for all $x \in \mathbb{R}^{V(G)}$, there exist a finite simple graph $H$ satisfying $y^\top A_H y \le r \|y\|_2^2$ for all $y \in \mathbb{R}^{V(H)}$ and a clique $C \subseteq V(H^k)$ such that $G^k$ admits a proper coloring with as many colors as there are vertices in $C$.

## Formal Verification Boundary

| Layer | What is established |
|---|---|
| **Root Lean 4 theorem** (stated in `Challenge.lean`, proved in `src/Main.lean`) | Exact frozen statement `SpectralWegner3Sqrt2.spectral_wegner_3_over_sqrt2`: for all $k \ge 1$, $1 \le r \le 3/\sqrt{2}$, and finite simple graphs $G$ obeying the Rayleigh spectral cap $r$, existence of $H$ obeying the same cap $r$ and a clique $C$ in $H^k$ such that $G^k$ admits a proper coloring with as many colors as there are vertices in the clique. |
| **Internal Lean 4 lemmas** (`src/Lemmas/*.lean`) | Component reduction (including the empty graph) and depth-ordered chordal coloring of tree powers (`SWComponents`, `SWTree`, `SWGreedy`); self-contained Rayleigh reduction to closed quipus without invoking Woo–Neumaier (`SWRayleigh`, `SWShapeNoFork`, `SWShape`); cycle Green kernel recurrence and necessary Schur inequality specialized to $z = 3/\sqrt{2}$, giving tooth packing gaps (`SWGreenCycle`, `SWGreen`, `SWPacking`); short-circumference deep color reuse and explicit paired-column Ferrers threshold coloring and clique giving $\chi(G^k) = \omega(G^k)$ on $H = G$ (`SWShortDeep`, `SWShortShallow`, `SWShortFerrers`, `SWShort`); deep-vertex clique peeling, variable-slot second circular palette (`SWSlots`), direct rational Rayleigh lower bounds and edge-budget periodic comparison-cycle witnesses at thresholds $z \in \lbrace 523/250, 5267/2500, 423/200 \rbrace$ (`SWCombBudgetCert`, `SWCombOriginalBudget`, `SWCombTable`, `SWCombWitness`, `SWCapacity`, with `SWSeparators` also checking the rational Schur separator bounds); analytic $L \ge 6(k+1)$ and $k \ge 500$ slot-arithmetic bounds (`SWHalfFits`, `SWUnitLarge`); kernel-checked dyadic bisection cover for $5 \le k < 500$ (`SWFiniteFits`, `swFiniteFits` via `decide +kernel`); and the doubled-circle embedding into $C_{2L-1}$ of circumference $3(2k+1)$ resolving all three exceptional pairs $(5, 17)$, $(7, 23)$, $(9, 29)$ (`SWDoubledEmbedding`, `SWExceptionalColor`). |
| **Outside Lean 4** | Lean 4 proves the witness-and-coloring assertion of Theorem 1.1 (`Challenge.lean`); the final equality $\chi_\lambda(k, r) = \omega_\lambda(k, r)$ of the two bounded integer maxima follows as in Section 1.2 and is not a separate Lean conjunct. Supplementary calculations outside the formal theorem are: the illustrative 1,440-cycle calculation (Remark 1.2), the general $z > 2$ Schur equivalence remark (Remark 2.3), the 6-cycle with a single leaf observation in Section 4.2, the identification of the certified one-sided lower bounds $L_B$ in Table 1 as exact nine-digit floors (Lean certifies the one-sided separator inequalities in `SWSeparators`), the exhaustive tightness check of the nine exceptional triples in Section 5, and the concrete spectral-radius check $\lambda_1(G) < 3/\sqrt{2}$ for the specific Figure 1 graph (the general doubled-circle embedding of Proposition 5.3 is formally verified in Lean). |

## Verification Certificate

- **Lean toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib revision:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Root theorem:** `SpectralWegner3Sqrt2.spectral_wegner_3_over_sqrt2`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`)
- **`Challenge.lean` SHA-256:** `964d5ee4192ba5efc73f8d0b8a24b6d6594355110ae5f2a242e65b459bdb3a6c`
- **`src/Main.lean` SHA-256:** `e541a4342ac0d803d1876cabfe8da9bc4dc59bb4c0a98562f2f7611344034ffc`
- **Codebase size:** 63 `.lean` files / 2,891 lines under `src/` (61 active modules / 2,889 lines in the transitive import closure of `src/Main.lean`)
- **Accepted verification runs:**
  - Archived `lake comparator` (plain mode, exit code `0`, `Your solution is okay!`): accepted by both `nanoda` and `lean-default`.
  - Default `lake build`: passes cleanly (9,111 jobs, 0 errors; `lake build Main` builds 9,109 jobs).

## Reproduction Instructions

### 1. Build and inspect axioms

From this directory (containing `lean/` with `lakefile.toml` and `comparator.json`), with `elan` / `lake` installed (`leanprover/lean4:v4.35.0`):

```bash
cd lean
lake exe cache get
lake build
lake env lean --stdin <<'EOF'
import Main
#print axioms SpectralWegner3Sqrt2.spectral_wegner_3_over_sqrt2
EOF
```

### 2. Replay the challenge-vs-solution comparator

From this directory (requires Linux or WSL, the pinned toolchain `leanprover/lean4:v4.35.0`, and `bubblewrap`):

```bash
cd lean
export PATH="$(lean --print-prefix)/bin:$PATH"
# Historical accepted check (plain mode):
lake comparator
# Strict paranoid check (not part of the archived run above):
lake comparator --paranoid
```

### 3. Compile the LaTeX manuscript

From this directory:

```bash
tectonic paper.tex
```

### 4. Check the finite examples outside Lean

From the result-directory root, run `python3 verify_finite_examples.py` with Python 3.8 or later. The script checks the 21-vertex graph in Figure 1, including both vertices on the tooth at site 8. A positive integer vector certifies the spectral bound and all 210 distinct vertex pairs satisfy the doubled-circle distance and coloring checks. It also checks the three square-root floors in Table 1 and the periodic Schur factor in Remark 1.2 using integer arithmetic. For the three exceptional circumference pairs in Section 5, it enumerates every admissible slot count in all four tiers. Nine of the twelve combinations exceed their palette budget by one.
