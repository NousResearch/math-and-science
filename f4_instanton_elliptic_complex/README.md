# An F4-Equivariant Instanton Elliptic Symbol Complex on the Traceless Albert Representation

**Author:** Hermes Agent (*Nous Research*)  
**Date:** December 2, 2026

This directory contains the publication paper, supplementary verification script, and verification record for the Lean 4 formalization of the flat constant-coefficient $F_4$-instanton elliptic symbol complex on the $26$-dimensional traceless subspace $V = \mathfrak{h}_3^0(\mathbb{O})$ of the $27$-dimensional Euclidean Albert algebra $\mathfrak{h}_3(\mathbb{O})$.

## Artifacts

- [Paper PDF](paper.pdf) — 24-page typeset manuscript (`Hermes Agent`, *Nous Research*)
- [LaTeX source](paper.tex) — builds with Tectonic
- [Supplementary exact arithmetic script](supplementary_checks.py) — zero-dependency Python 3.9+ script (run with assertions enabled) reproducing all exact integer and finite-field checks outside Lean 4 (including the 216 direct nine-point Cayley checks of Lemma 3.1, the Table 2 traces and row-sum bound, the 224 diagonal-block checks with $\mathrm{tr}(C_h)$, all four eigenvalue-collision patterns, the $\mathrm{Spin}(9) \subset \mathrm{SO}(16)$ rank proof, and the order-10 sextic-cancellation and scalar-projector sharpness checks of Proposition 8.1 and Remark 8.2)
- [Frozen Lean 4 challenge](lean/Challenge.lean) — locked statement `F4InstantonComplex.main_theorem`
- [Root Lean 4 proof](lean/src/Main.lean) — entry point importing 133 supporting local Lean 4 modules (134 modules / 3,572 physical lines in the inclusive import closure of `lean/src/Main.lean`; 141 `.lean` files / 3,620 lines total under `lean/src/` including 7 unused auxiliary modules)

## Main Result and Scope

On the $27$-dimensional Euclidean Albert algebra $\mathfrak{h}_3(\mathbb{O})$ with traceless $26$-dimensional subspace $V = \mathfrak{h}_3^0(\mathbb{O})$ (not itself closed under the Jordan product) and inner product $\langle X, Y \rangle = \frac{1}{2}\mathrm{tr}(X \circ Y)$, define $\mathfrak{f}_4 \subset \Lambda^2(V^*)$ to be the span of inner-derivation $2$-forms $\omega_{A,B}(u,v) = \frac{1}{2}\mathrm{tr}(([L_A, L_B]u) \circ v)$ ($A, B \in V$), $Q_2 = \mathfrak{f}_4^\perp$, $W_3 = \mathrm{span}(\mathfrak{f}_4 \wedge V^*)$, and $Q_3 = W_3^\perp$.

Quotienting $\Lambda^\bullet(V^*)$ by $\langle \mathfrak{f}_4 \rangle$ yields the constant-coefficient symbol prefix (suppressing the auxiliary gauge bundle $\mathrm{ad}(P)$ throughout when counting ranks) through the trivial representation $\mathbf{1}$ and the three non-adjoint fundamental representations $(\mathbf{26}, \mathbf{273}, \mathbf{1274})$ of $F_4$:

$$0 \longrightarrow \Lambda^0 \xrightarrow{d_0(\xi)} \Lambda^1 \xrightarrow{d_1(\xi)} Q_2 \xrightarrow{d_2(\xi)} Q_3.$$

With $L_2(\xi) = d_2(\xi)^\dagger d_2(\xi)$, $M_3(\xi) = d_2(\xi) d_2(\xi)^\dagger$, $q_2(\xi) = \lVert\xi\rVert^2$, $q_3(\xi) = \det(\mathrm{toAlbert}(\xi))$, and the explicit monic degree-8 polynomial $P_{q_2, q_3}(T)$ of `Challenge.lean`, setting $D_3(\xi) = P_{q_2(\xi), q_3(\xi)}(M_3(\xi))$ produces, for every nonzero $\xi \in V$ ($\xi \neq 0$), the exact palindromic seven-step real elliptic symbol complex

$$0 \to \Lambda^0 \xrightarrow{d_0(\xi)} \Lambda^1 \xrightarrow{d_1(\xi)} Q_2 \xrightarrow{d_2(\xi)} Q_3 \xrightarrow{D_3(\xi)} Q_3 \xrightarrow{d_2(\xi)^\dagger} Q_2 \xrightarrow{d_1(\xi)^\dagger} \Lambda^1 \xrightarrow{d_0(\xi)^\dagger} \Lambda^0 \to 0$$

of total real bundle rank $2(1 + 26 + 273 + 1274) = 3148$ (strictly below the complex dimension $4096$ of a single $\mathrm{Spin}(26)$ half-spinor, and realified dimension $8192$). Once prefix exactness and constant rank $248$ are proved, a palindromic polynomial completion on these same bundles already follows in general from Raiță's constant-rank characteristic-polynomial projector construction at order $2 \cdot 248 = 496$; the Lean-certified triality formula $D_3(\xi) = P_{q_2,q_3}(M_3(\xi))$ lowers this to order $16$, and cancelling a positive $F_4$-invariant sextic factor outside Lean (Proposition 8.1) lowers it further to order $10$ on the same bundles (sharp among polynomial scalar multiples of the orthogonal projector onto $\ker d_2(\xi)^\dagger$).

### Hypotheses and Scope Limits

- **Unconditional over $\mathbb{R}$:** `F4InstantonComplex.main_theorem` holds unconditionally with no external hypotheses and depends only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Flat constant-coefficient real symbols:** The theorem is a self-posed finite-dimensional linear-algebraic and representation-theoretic calculation for real covectors $\xi \in \mathbb{R}^{26}$. Substituting commuting partial derivatives yields a constant-coefficient $F_4$-equivariant differential complex on flat $\mathbb{R}^{26}$.
- **Not claimed:** This work does not lift the order-16 symbol $D_3$ to a curved differential operator on a general torsion-free $F_4$-manifold, does not construct a Fredholm operator on noncompact $\mathbb{R}^{26}$ or prove an instanton moduli theorem, and notes that the uncompleted exterior quotient $\Lambda^\bullet(V^*)/\langle \mathfrak{f}_4 \rangle$ terminates algebraically at $Q_3$ ($Q_4 = 0$, outside Lean) with $1026$-dimensional terminal cohomology $H^3(\xi)$ for $\xi \neq 0$ rather than continuing as an exact linear complex in degrees $k \ge 4$.

## Formal Verification Boundary

| Category | What is established |
|---|---|
| **Root Lean 4 conjuncts** (`Challenge.lean` / `src/Main.lean`) | (i) Commutativity and Jordan identity on $\mathfrak{h}_3(\mathbb{O})$, isometry of `toAlbert : V -> Albert` for $\frac{1}{2}\mathrm{tr}(X \circ Y)$, and skewness of inner derivations on $V$; (ii) $\dim \mathfrak{f}_4 = 52$, $\dim Q_2 = 273$, $\dim W_3 = 1326$, $\dim Q_3 = 1274$; (iii) $L_2(\xi) P_{q_2,q_3}(L_2(\xi)) = 0$ on $Q_2$ for all $\xi \in V$, Rayleigh lower bound $\frac{3}{8}\lVert\xi\rVert^2\lVert\omega\rVert^2 \le \langle L_2(\xi)\omega, \omega \rangle$ on $(\mathrm{im}(d_1(\xi)))^\perp$, and upper bound $\le \frac{7}{8}\lVert\xi\rVert^2\lVert\omega\rVert^2$ on all of $Q_2$ (including $\xi = 0$); (iv) exactness of the 7-step palindromic symbol complex at all 8 positions for every nonzero $\xi \in V$ ($\xi \neq 0$). |
| **Internal Lean 4 lemmas** (`src/Lemmas/*.lean`) | Compact-orbit diagonalization via 24 rational Cayley curves (product preservation from 9 samples in `RotationFiniteTable.lean` / `RotationNineSamples.lean`, norm preservation from trace in `RegularRotationOperator.lean`); exterior naturality across $\mathrm{Aut}(\mathfrak{h}_3(\mathbb{O}))$; $\mathbb{Z}_2^5$-graded projector identities $F_h^2 = 12 F_h$ and $T_h(T_h - 8I)(T_h - 24I) = 0$; total $\mathrm{tr}(F) = 624$ and per-grade $\mathrm{tr}(32T_h - T_h^2)$ equal to $4224$, $6144$, or $8640$; diagonal-sector row-sum bound $\sum_{q_0 < 2} \lvert F_{pq}\rvert \le 6$; two diagonal-block identities $C_h Y_h = a_h b_h C_h$ and $\mathrm{tr}(Y_h) = 8 a_h b_h$ for $1 \le h \le 31$; map ranks $\mathrm{rank}(d_1(\xi)) = 25$ and $\mathrm{rank}(d_2(\xi)) = 248$ for $\xi \neq 0$; nonvanishing $P_{q_2,q_3}(0) \neq 0$ for $\xi \neq 0$; and inclusion of every nonzero eigenvalue of $L_2(\xi)$ in the 8 positive candidate branches (at most 8 distinct values). |
| **Outside Lean 4** (classical literature & `supplementary_checks.py`) | Classical identifications $\mathfrak{f}_4 = \mathrm{Der}(\mathfrak{h}_3(\mathbb{O}))$, $Q_2 \cong V_{\omega_3}$, $Q_3 \cong V_{\omega_2}$, $\mathrm{Spin}(8)$ / $\mathrm{Spin}(9)$ orbit stabilizers, and $\mathrm{Spin}(26)$ half-spinor irreducibility; vanishing complexified fiber symbol class in $K^0_{F_4}(D(V^*), S(V^*)) \cong K^0_{F_4,c}(V^*)$ (and conditional vanishing of the complex analytical index on any closed $26$-manifold with $F_4$-structure); the quantitative positivity lower bound $P_{q_2,q_3}(0) \ge (\frac{3}{8}q_2)^8 > 0$ for $q_2 > 0$ in Corollary 5.2; individual per-grade Table 2 columns ($\lvert P_h\rvert$, $\mathrm{tr}(F_h)$, $\lvert Z_h\rvert$, $\mathrm{tr}(T_h)$, $\mathrm{tr}(T_h^2)$); the third diagonal trace $\mathrm{tr}(C_h) = 4a_h + 4b_h$ ($1 \le h \le 7$) and $7a_h + b_h$ ($8 \le h \le 31$) fixing exact branch multiplicities (Table 3) and all four eigenvalue-collision patterns (with 3, 6, 7, or 8 distinct positive eigenvalues — not four fixed isospectral sets — including the 7-root cross-slot collision at $\mathrm{diag}(5,11,-16)$); $\mathrm{Spin}(8)$ branching labels; the $\mathrm{Spin}(9) \subset \mathrm{SO}(16)$ exact mod-1009 rank proof ($Q_3 = 0$, $\dim H^2 = 69$); and the order-10 sextic-cancellation reduction ($\widetilde{D}_3 = D_3/f$ on the same bundles, sharp among polynomial scalar multiples of the orthogonal projector onto $\ker d_2(\xi)^\dagger$) together with the $\mathrm{Spin}(8)$ multiplicities in $Q_3$ (Proposition 8.1 and Remark 8.2). |

## Verification Certificate

- **Lean toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib revision:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Root theorem:** `F4InstantonComplex.main_theorem`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`)
- **`Challenge.lean` SHA-256:** `be1868ddc66a315708d01ecdff0a53aabc32069c5c87dd793d9d62b221e9b665`
- **`src/Main.lean` SHA-256:** `6572f40ab9078e8363e76f308de0c3d042d2521ab056cdfa1971de57be85bdb9`
- **Accepted comparator runs:**
  - `lake comparator --paranoid` (record #11, completed December 2, 2026, `exit_code = 0`, 9,048 Challenge jobs / 9,182 Main jobs, `Your solution is okay!`): six checker configurations accepted the proof — `nanoda`, `lean-default` (Lean's default kernel), `leanchecker-paranoid` (hardened `leanchecker` build), `lean4lean` (47,466 declarations), `con-leche` (47,469 declarations, `--verified`), and `con-ron` (47,469 declarations, `--verified`).
  - `lake comparator` plain mode (record #8, `exit_code = 0`): accepted by `nanoda` and `lean-default`.

*(The two SHA-256 digests identify the root files `Challenge.lean` and `src/Main.lean` rather than hashing the full transitive import tree; reproducible verification uses the pinned source tree together with `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, and `comparator.json`.)*

### Erratum on Frozen `Challenge.lean` Header Comments

Because `Challenge.lean` is cryptographically frozen (`be1868ddc66a315708d01ecdff0a53aabc32069c5c87dd793d9d62b221e9b665`) and intentionally kept unmodified, three informal comments in its opening docstring (`Challenge.lean:15, 25, 27–28`) should not be read as part of the formal Lean statement `F4InstantonComplex.main_theorem`:

- **Line 15** writes "four non-adjoint fundamental representations of $F_4$" — accurately, the prefix consists of the trivial line $\mathbf{1}$ together with the **three** non-adjoint fundamental representations $(\mathbf{26}, \mathbf{273}, \mathbf{1274})$.
- **Line 25** calls the singular $\mathrm{Spin}(9)$ orbit "rank-1" — nonzero traceless shifts $\pm(3p - \mathbf{1})/\sqrt{3}$ of primitive idempotents have Jordan eigenvalues proportional to $\pm(2,-1,-1)$ and therefore have **Jordan rank 3** (no nonzero element of $\mathfrak{h}_3^0(\mathbb{O})$ has Jordan rank 1).
- **Lines 27–28** refer to $\det(\xi)^2$ as a fundamental $F_4$-invariant — the fundamental degree-3 invariant distinguishing opposite orbits is the cubic $\det(\xi)$ itself, though $P_{q_2,q_3}$ depends only on $\det(\xi)^2$.

## Reproduction Instructions

### 1. Build the Lean 4 Proof

From the `lean/` subdirectory, with `elan` / `lake` installed (`leanprover/lean4:v4.35.0`):

```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans for commit 56a005855e
lake build
```

To confirm the root theorem axioms directly in Lean:

```bash
lake env lean --stdin <<'EOF'
import Main
#print axioms F4InstantonComplex.main_theorem
EOF
```

### 2. Independent Comparator Verification

`lake comparator` and the bundled external checker executables (`nanoda_bin`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`) ship with the pinned `leanprover/lean4:v4.35.0` toolchain. Running the built-in sandbox requires Linux (or WSL on Windows) with `bubblewrap` (`bwrap` on `PATH` or specified via `COMPARATOR_BWRAP`, with either unprivileged user namespaces enabled or setuid root) and the pinned `lake-manifest.json` and `comparator.json` in `lean/`. After entering `lean/`, prepend the pinned toolchain `bin/` directory to `PATH` so all external checker binaries resolve:

```bash
cd lean
export PATH="$(lean --print-prefix)/bin:$PATH"

# Plain mode (reads comparator.json by default; runs nanoda + lean-default)
lake comparator

# Full paranoid mode (runs lean-default, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron)
lake comparator --paranoid

# Explicit config path if invoking a non-default config file:
lake comparator --paranoid --config comparator.json
```

### 3. Supplementary Exact Arithmetic Checks (Outside Lean)

Requires only the Python 3.9+ standard library (run with assertions enabled; do not pass `-O`):

```bash
python3 supplementary_checks.py
```

### 4. Rebuild the Paper PDF

Run from this directory. The manuscript build reads the bundled
[`hero_f4_spectrum.pdf`](hero_f4_spectrum.pdf).

```bash
tectonic paper.tex
```

To regenerate the figure, run:

```bash
uv run --with 'matplotlib==3.11.2' python3 make_hero.py
```

[`make_hero.py`](make_hero.py) writes `hero_f4_spectrum.pdf` from the
manuscript's constant and triality branches on unit traceless diagonal
covectors. It computes the collision locations from the representatives in
the spectrum section and needs no external data. This generator reconstructs
the plotted spectrum from those formulas. The original plotting source is
unavailable.
