# Shortening a full-block MSRD code to dimension four

Let $C$ be a non-degenerate $K$-linear maximum sum-rank distance code over $K=\mathbb F_{q^2}$ with $t$ blocks of length two over $F=\mathbb F_q$. Write $k=\dim_K C$, $N=2t$, and $\kappa=\min(k,N-k)$. For every $\kappa\ge4$, the dimension-four theorem gives the coding-theoretic corollary

$$
t\le q-1+\left\lceil\frac{\kappa-4}{2}\right\rceil,
\qquad\text{equivalently}\qquad
\max(k,2t-k)\le 2q-5.
$$

## Proof

Use $C$ or its $K$-linear dual to begin in dimension $\kappa$. The dual is again non-degenerate and MSRD with the same block profile. Shorten $j=\kappa-4$ coordinates, taking both coordinates of $\lfloor j/2\rfloor$ blocks and, for odd $j$, one coordinate from the next block. Shortening preserves the MSRD property and gives dimension $\kappa-j=4$. [Astore–Zullo, Lemmas 6.2 and 6.3(ii) and Remark 6.4](https://arxiv.org/pdf/2610.23633#page=18)

Put $b=\lceil j/2\rceil$. For odd $j$, puncture the single coordinate left in the partially shortened block. Before puncturing, the length is $2(t-b)+1$. Since $\kappa\le t$ and $b\le\kappa-4$, we have $t-b\ge4$. The length therefore exceeds four, as required for puncturing to preserve dimension and the MSRD property. For even $j$, shortening has already removed all $b$ chosen blocks. Both cases give a dimension-four MSRD system on $t-b\ge4$ full blocks. [Astore–Zullo, Lemma 6.3(i)](https://arxiv.org/pdf/2610.23633#page=18)

The dimension-four theorem now gives $t-b\le q-1$. For the equivalent formulation, $2t-\kappa=\max(k,2t-k)$ has the same parity as $\kappa$. For even $\kappa$, the first inequality gives $2t-\kappa\le2q-6$. For odd $\kappa$, it gives $2t-\kappa\le2q-5$. The parity also gives the converse. This argument uses external coding-theoretic reductions together with the geometric theorem proved in Lean. [Dimension-four theorem at the audited revision](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/msrd_full_blocks_dim4_m2/lean/Challenge.lean)

## Consequences and comparison

- When $\kappa=4$, the block bound holds in dimension four and in codimension four. For $q\ge5$ it is attained in both cases by linearized Reed–Solomon codes and their duals. [Martínez-Peñas, Theorem 4 and Proposition 45](https://arxiv.org/pdf/1710.03109)
- For $q\in\{2,3,4\}$, the condition $\kappa\ge4$ forces $\max(k,2t-k)\ge4$, whereas $2q-5\le3$. This excludes every dimension in that range.
- For quadratic extensions, the right-hand side in Astore–Zullo's Corollary 6.14 is $q-1+\lfloor(\kappa-2)/2\rfloor+\mathbf1_{\kappa\text{ odd}}$. The displayed block bound reduces it by one. For $\kappa>4$ it still allows more than $q-1$ blocks. [Astore–Zullo, Corollary 6.14 and Conjecture 6.21](https://arxiv.org/pdf/2610.23633#page=23)

For odd $\kappa\ge5$, one can also shorten $(\kappa-3)/2$ whole blocks to dimension three and apply the known dimension-three bounds. There are at least $(\kappa+3)/2\ge4$ remaining blocks, so the exceptional three-block system over $\mathbb F_9/\mathbb F_3$ cannot occur. For $q\ge4$, the dimension-three bound gives at most $q-1$ remaining blocks, and for $q=2,3$ the packing bound of at most $q$ already rules out four. For even $\kappa$, reducing to dimension three and puncturing the remaining singleton would cost one more full block than reducing to dimension four. [Astore–Zullo, Corollary 6.14 and Theorem 6.18](https://arxiv.org/pdf/2610.23633#page=23) · [Zhang](https://doi.org/10.5281/zenodo.24594633) · [He](https://doi.org/10.5281/zenodo.24767534)
