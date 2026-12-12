# Stronger coding bounds for tripartite multiplication signatures

In the fixed-signature, ancilla-free phase-polynomial model, suppose the frozen tripartiteness and no-zero-divisor hypotheses hold at degree $k$. A parity list of length $r$ then gives a binary self-orthogonal linear code of length $r$, dimension $3k$ and minimum distance at least $2k+2$, by the [manuscript's tripartite slice-rank lemma](paper.tex). This input gives the following finite lower bounds and an asymptotic lower slope. The deductions below are outside the frozen Lean declarations.

| Degree $k$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum number of parity columns, lower bound | 33 | 39 | 49 | 55 | 65 | 71 | 82 |

## A second set of nonnegative weight counts

Let $M=2^{3k}$ and $A_i$ count the codewords of weight $i$. Then $A_0=1$, and every other possible weight is even and at least $2k+2$. Set $K_j(i)=[z^j](1-z)^i(1+z)^{n-i}$. The ordinary MacWilliams counts satisfy $M B_j=\sum_i K_j(i)A_i$ and $B_j\ge A_j$ because $C\subseteq C^\perp$.

On $C$, the map $c\mapsto\mathrm{wt}(c)/2\bmod 2$ is linear because the addition law for weight subtracts twice the size of the overlapping supports, which has even cardinality by self-orthogonality. Extend that linear functional to the ambient space, so that it equals $v\cdot c$ on $C$. The coset $v+C^\perp$ is the shadow. If $S_j$ counts its weight-$j$ words, character orthogonality gives

$$
M S_j=\sum_i(-1)^{i/2}K_j(i)A_i\ge0.
$$

Indeed, summing $(-1)^{(x+v)\cdot c}$ over $c\in C$ gives $M$ if $x$ belongs to the coset and zero otherwise. Summing next over all weight-$j$ vectors $x$ produces $K_j(i)$ for each weight-$i$ codeword. This proof also covers a doubly-even code, whose shadow is the ordinary dual. [Rains and Sloane, §5, shadow of a binary code](https://arxiv.org/abs/math/0208001)

## Exact certificates

For each claimed bound $b$, take $n=b-1$. Appending zero coordinates to any shorter candidate preserves dimension, distance and self-orthogonality. At this single length it therefore suffices to rule out the required weight distribution. Moving the $i=0$ summand to the right in the two families above yields row bounds with the same right-hand side $\binom nj$ and the following coefficients at nonzero weight $i$.

$$
M\mathbf1_{i=j}-K_j(i),\qquad -(-1)^{i/2}K_j(i).
$$

The ordinary rows used have $j>0$. Multiply each selected row by its stored nonnegative multiplier. If the least combined coefficient over all admissible $i$ is $a>0$ and the combined right-hand side is $b_0$, then $a(M-1)\le b_0$ is necessary. The [standalone Python verifier](scripts/check_shadow_bounds.py) recomputes every coefficient over the rationals and checks the strict reverse inequality at all seven lengths. For example, degree 10 at length 81 requires 1,073,741,824 words, while the certificate bounds their count by 988,851,267. Run `python3 scripts/check_shadow_bounds.py` from this directory. The listed lower bounds make no existence claim at the next length.

## The asymptotic slope

For any sequence of such targets, put $c=\liminf r_k/k$. If $c$ is finite, along a subsequence the code rate approaches $3/c$ and its guaranteed relative-distance threshold approaches $\delta=2/c$. The manuscript gives $c\ge7$. The binary rate bound of McEliece, Rodemich, Rumsey and Welch, Eq. (1.4), implies, for $0\le u\le 1-2\delta$,

$$
3/c\le1+g(u^2)-g\big(u^2+2\delta(1+u)\big),\qquad
g(x)=H_2\big((1-\sqrt{1-x})/2\big).
$$

Here $H_2$ is binary entropy in bits. Apply the bound at distances below $2/c$ and take the limit by continuity. The fixed choice $u=3/8$ is admissible for $c\ge7$. The right side increases with $c$ and $3/c$ decreases. Their crossing lies between $8.19248148$ and $8.19248150$, giving $\liminf r_k/k>8.19248$. This statement allows finite-length exceptions. [Primary source, pp. 157–158](https://authors.library.caltech.edu/records/3mas1-6h321)

A self-contained comparison uses a binary ball of radius $\lfloor\rho n\rfloor$, $\rho<1/2$. If it contains $L$ codewords, summing their ordered pairwise distances coordinatewise gives $L(L-1)d\le2L^2 n\rho(1-\rho)$ by concavity. Thus $L$ is bounded if $2\rho(1-\rho)<2/c$ with fixed slack. Averaging ball centers then yields $3/c\le 1-H_2(\rho)$. Taking $\rho$ up to $(1-\sqrt{1-4/c})/2$ gives the elementary slope $7.77207016$ as a lower bound.
