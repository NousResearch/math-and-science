# Exact E VIII dimensions and first two symbol ranks

Run `python3 e8_dimensions.py` from this directory with Python 3.9 or later. The script uses the standard library and checks the SHA-256 digests of the packaged E VIII model and challenge before reconstructing the integer Fock matrices in `so16FockEntry` and `so16Entry`. It verifies the four real dimensions in the first conjuncts of `main_theorem` and the ranks of $d_0$ and $d_1$ at every nonzero real covector. The spectral gap, existence and homogeneity of the middle symbol, and exactness at every nonzero covector require separate proofs. [Packaged model](lean/e8-so16-instanton-elliptic-complex/src/Lemmas/Model.lean) · [Frozen statement](lean/e8-so16-instanton-elliptic-complex/Challenge.lean) · [Dimension checker](e8_dimensions.py)

The 120 reconstructed matrices are skew-symmetric. Their upper triangles give 120 two-forms $h_g$. The integer Gram matrix of these forms is diagonal, with eight entries equal to 64 and 112 equal to 32. Thus their real span has dimension 120 and its orthogonal complement $Q_2$ has dimension $\binom{128}{2}-120=8008$.

For each $g$, all nonzero coordinates $(a,b)$ of $h_g$ have the same bitwise exclusive-or $a\mathbin{\mathrm{xor}}b=\delta_g$. In the wedge matrix with columns $e_i\wedge h_g$, every nonzero entry of such a column has row index $(r,s,t)$ with $r\mathbin{\mathrm{xor}}s\mathbin{\mathrm{xor}}t=i\mathbin{\mathrm{xor}}\delta_g$. Grouping by that value gives 128 disjoint blocks. Each block has one column for each $g$ and 2,247 nonzero rows.

In every block the checker finds 119 independent rows modulo the prime 1009. A nonzero minor modulo 1009 gives the same rank lower bound over the reals. The checker also lifts a modular null vector to a nonzero integer vector and verifies its product against every original integer row. The 120-column block therefore has real rank exactly 119. Summing the block ranks gives $\dim W_3=128\cdot119=15232$ and $\dim Q_3=\binom{128}{3}-15232=326144$.

## Ranks at every nonzero real covector

Let $H=\operatorname{span}_{\mathbb R}\{h_g\}$ and let $W:V\otimes H\to\Lambda^3 V$ send $x\otimes h$ to $x\wedge h$. Each block of $W$ has a one-dimensional kernel. Write $v_s$ for its checked integer null vector at block index $s$. The kernel of $W$ is therefore parametrized by $u\in\mathbb R^{128}$. Its component in the $h_g$ direction is $B_g u$, where $B_ge_s=v_s[g]e_{s\mathbin{\mathrm{xor}}\delta_g}$.

The checker verifies that every $v_s[0]$ is $1$ or $-1$, so $B_0$ is a signed permutation matrix. It constructs $S=(B_8+B_{10})B_0^{-1}$ and checks that every row and column has a single entry of magnitude two and that opposite entries have opposite signs. With this normalization $S^T=-S$ and $S^TS=4I$. Doubling the matrix would give $(2S)^T(2S)=16I$.

For $u\ne0$, the vectors $y=B_0u$ and $Sy=(B_8+B_{10})u$ are nonzero and orthogonal. In a simple tensor $x\otimes h$, all components in the $h_g$ directions are scalar multiples of $x$. Thus $\ker W$ contains no nonzero simple tensor.

Fix $\xi\ne0$. If $h=\xi\wedge\eta$ belongs to $H$, then $W(\xi\otimes h)=0$, so $h=0$. Orthogonal projection onto $Q_2=H^\perp$ is therefore injective on $\xi\wedge V$. The map $\eta\mapsto\xi\wedge\eta$ has kernel $\mathbb R\xi$, giving $\operatorname{rank}d_1(\xi)=127$. Since $d_0(\xi)$ sends $1$ to $\xi$, its rank is one. The remaining uniform rank bounds in the model concern $d_2$ and $d_3$.
