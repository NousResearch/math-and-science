# Exact E VIII dimensions and symbol ranks

Run `python3 e8_dimensions.py` from this directory with Python 3.9 or later. The script uses the standard library and checks the SHA-256 digests of the packaged E VIII model and challenge before reconstructing the integer Fock matrices in `so16FockEntry` and `so16Entry`. It verifies the four real dimensions in the first conjuncts of `main_theorem` and the ranks of $d_0$ and $d_1$ at every nonzero real covector. The split-axis and quartic checks below establish the remaining uniform rank bounds. Together with the separate Lean implication, they check the spectral gap, the polynomial middle symbol and exactness in the frozen conclusion. [Packaged model](lean/e8-so16-instanton-elliptic-complex/src/Lemmas/Model.lean) · [Frozen statement](lean/e8-so16-instanton-elliptic-complex/Challenge.lean) · [Dimension checker](e8_dimensions.py)

The 120 reconstructed matrices are skew-symmetric. Their upper triangles give 120 two-forms $h_g$. The integer Gram matrix of these forms is diagonal, with eight entries equal to 64 and 112 equal to 32. Thus their real span has dimension 120 and its orthogonal complement $Q_2$ has dimension $\binom{128}{2}-120=8008$.

For each $g$, all nonzero coordinates $(a,b)$ of $h_g$ have the same bitwise exclusive-or $a\mathbin{\mathrm{xor}}b=\delta_g$. In the wedge matrix with columns $e_i\wedge h_g$, every nonzero entry of such a column has row index $(r,s,t)$ with $r\mathbin{\mathrm{xor}}s\mathbin{\mathrm{xor}}t=i\mathbin{\mathrm{xor}}\delta_g$. Grouping by that value gives 128 disjoint blocks. Each block has one column for each $g$ and 2,247 nonzero rows.

In every block the checker finds 119 independent rows modulo the prime 1009. A nonzero minor modulo 1009 gives the same rank lower bound over the reals. The checker also lifts a modular null vector to a nonzero integer vector and verifies its product against every original integer row. The 120-column block therefore has real rank exactly 119. Summing the block ranks gives $\dim W_3=128\cdot119=15232$ and $\dim Q_3=\binom{128}{3}-15232=326144$.

## Ranks at every nonzero real covector

Let $H=\operatorname{span}_{\mathbb R}\{h_g\}$ and let $W:V\otimes H\to\Lambda^3 V$ send $x\otimes h$ to $x\wedge h$. Each block of $W$ has a one-dimensional kernel. Write $v_s$ for its checked integer null vector at block index $s$. The kernel of $W$ is therefore parametrized by $u\in\mathbb R^{128}$. Its component in the $h_g$ direction is $B_g u$, where $B_ge_s=v_s[g]e_{s\mathbin{\mathrm{xor}}\delta_g}$.

The checker verifies that every $v_s[0]$ is $1$ or $-1$, so $B_0$ is a signed permutation matrix. It constructs $S=(B_8+B_{10})B_0^{-1}$ and checks that every row and column has a single entry of magnitude two and that opposite entries have opposite signs. With this normalization $S^T=-S$ and $S^TS=4I$. Doubling the matrix would give $(2S)^T(2S)=16I$.

For $u\ne0$, the vectors $y=B_0u$ and $Sy=(B_8+B_{10})u$ are nonzero and orthogonal. In a simple tensor $x\otimes h$, all components in the $h_g$ directions are scalar multiples of $x$. Thus $\ker W$ contains no nonzero simple tensor.

Fix $\xi\ne0$. If $h=\xi\wedge\eta$ belongs to $H$, then $W(\xi\otimes h)=0$, so $h=0$. Orthogonal projection onto $Q_2=H^\perp$ is therefore injective on $\xi\wedge V$. The map $\eta\mapsto\xi\wedge\eta$ has kernel $\mathbb R\xi$, giving $\operatorname{rank}d_1(\xi)=127$. Since $d_0(\xi)$ sends $1$ to $\xi$, its rank is one. The following split and quartic calculations handle $d_2$ and $d_3$.

## Second symbol on the 128 coordinate lines

Run `python3 e8_dimensions.py --coordinate-rank` to verify that $d_2(\xi)$ has rank 7,881 at each basis covector and on its nonzero real multiples. Write $H=\operatorname{span}\{\omega_g\}$ and let $\pi$ retain the triple coordinates avoiding index zero. The span $E=e_0\wedge\Lambda^2$ has dimension $\binom{127}{2}=8001$ and is the kernel of $\pi$. Since $e_0\wedge H\subset W_3$, wedging $Q_2=H^\perp$ and projecting to $Q_3$ has the same image as projecting $E$ to $Q_3$. Consequently

$$\operatorname{rank}d_2(e_0)=8001-\dim W_3+\operatorname{rank}(\pi|_{W_3}).$$

The checker discards triples containing index zero and finds 15,112 independent rows across the XOR blocks modulo 1009. This gives rank at least $8001-15232+15112=7881$. The opposite bound follows from $d_2(e_0)d_1(e_0)=0$ and the rank 127 of $d_1(e_0)$ established above. Indeed, wedging $e_0\wedge v$ again gives zero, and subtracting its $H$ component before the second wedge contributes only to $W_3$. Thus $\operatorname{rank}d_2(e_0)\le\dim Q_2-127=7881$.

To transfer this calculation, write $M_g$ for the skew matrix of $\omega_g$. The script checks that $M_0$ and the six sums $M_g+M_{g+2}$ for $g=8,12,16,20,24,28$ act as signed permutations of the basis. For each transformation it verifies that the induced action on every $\omega_g$ is another generator up to sign. These orthogonal transformations therefore preserve $H$, $W_3$, and their orthogonal complements. The script enumerates the orbit of the line through $e_0$ and verifies that it contains all 128 coordinate lines. The split-basis calculation below extends this result to every nonzero real covector.

## All four ranks at every nonzero real covector

| Map | Real rank |
| --- | ---: |
| $d_0$ | 1 |
| $d_1$ | 127 |
| $d_2$ | 7,881 |
| $d_3$ | 318,263 |

Run the following commands in this directory with Python 3.9 or later.

```sh
python3 e8_dimensions.py
python3 e8_split.py
python3 e8_quartic.py
```

The complex split basis is related to the packaged real basis by an invertible change of variables. The programs verify its action on all 120 two-forms. They compute the ranks at a split coordinate axis, verify the signed symmetries that carry it to all 128 split axes, and check that the diagonal action used to take a limit preserves the ideal. Every nonzero covector has a nonzero split component. Rescaling the diagonal action isolates its lowest-weight component. A minor nonzero at that limit yields the same rank lower bound at the original covector. Scalar extension preserves the rank of the real map. The upper bounds follow from consecutive wedge maps composing to zero and the dimensions of their common spaces. [Cubic rank and degeneration](e8_split.md) · [Exact quartic ranks and basis change](e8_quartic.md)

## Conditional Lean replay of the final argument

The following replay checks what follows from the conjunction `RealDims ∧ RealBounds` in the packaged model. It produces a separate theorem named `E8So16InstantonComplex.main_from_rank_and_dimension_bounds`. Its conclusion is the full conclusion of the frozen `main_theorem`. The conjunction is an explicit hypothesis of the generated theorem. In the original project, `real_bounds_dims` must prove it. [Frozen Main](lean/e8-so16-instanton-elliptic-complex/src/Main.lean) · [Original rank theorem](lean/e8-so16-instanton-elliptic-complex/src/Lemmas/RealBounds.lean)

The generator verifies the hashes of the challenge, model, eight helper files, and Main. It imports the packaged model, emits the eight helper bodies in dependency order with their local scopes separated, and replaces Main’s invocation of `real_bounds_dims` with the hypothesis. It verifies the SHA-256 digest of the complete generated source before emitting it. [Generator](e8_conditional.py)

From this directory, use the pinned Lean toolchain and the project's mathlib cache.

```sh
scratch=$(mktemp -d)
python3 e8_conditional.py > "$scratch/Conditional.lean"
(
  cd lean/e8-so16-instanton-elliptic-complex &&
  lake build +Lemmas.Model:olean &&
  lake env lean -j1 -s 32768 -DautoImplicit=false -DrelaxedAutoImplicit=false "$scratch/Conditional.lean"
)
```

A successful replay exits with status zero and reports `'E8So16InstantonComplex.main_from_rank_and_dimension_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]`. The implication has its dimensions and uniform rank bounds as explicit Lean hypotheses. The three Python checks above establish those hypotheses mathematically on the same frozen model. The independently checked conclusion and the whole-source Linux comparator have separate records. [Full-workspace replay evidence](https://github.com/NousResearch/math-and-science/pull/107)
