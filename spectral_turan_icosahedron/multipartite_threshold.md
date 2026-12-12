# The icosahedron spectral threshold among complete multipartite graphs

Let $I$ be the regular icosahedron graph, $T(m,r)$ the balanced complete $r$-partite graph on $m$ vertices, and $J_n=K_2\vee T(n-2,3)$. Among **complete multipartite** graphs on $n$ vertices containing no copy of $I$ as a subgraph, the unique maximizer of the adjacency spectral radius, up to isomorphism, is

| Order | Maximizer |
|---|---|
| $1\le n\le 11$ | $K_n$ |
| $12\le n\le 16$ | $K_8\vee T(n-8,1)$ |
| $17\le n\le 19$ | $K_5\vee T(n-5,2)$ |
| $n\ge20$ | $J_n$ |

Here $T(m,1)$ is an independent set. The switch at 20 is exact for this restricted class. The paper proves eventual optimality among **all** $I$-free graphs. At finite orders those other graphs still require a separate argument. The proof below uses the [manuscript](paper.tex) and the [frozen vertex labeling](lean/Challenge.lean). It is outside the Lean formalization.

## Which multipartite graphs contain the icosahedron?

For a complete multipartite graph with part sizes $a_i$, an embedding exists exactly when $\sum_i\min(a_i,3)\ge12$. Necessity follows from $\alpha(I)=3$. For sufficiency, choose integers $0\le c_i\le\min(a_i,3)$ totaling 12. Discard zero entries, then merge any two entries whose sum is at most three until no such pair remains. A final entry of size one would force every other entry to have size three, which is incompatible with a total of 12. The only terminal patterns are therefore the three rows below. Each row displays independent sets partitioning the 12 vertices of $I$.

| Pattern | Independent sets in the frozen labeling |
|---|---|
| $3,3,3,3$ | $\{0,6,8\},\{1,3,10\},\{2,4,11\},\{5,7,9\}$ |
| $3,3,2,2,2$ | $\{0,6,8\},\{1,3,10\},\{2,4\},\{5,11\},\{7,9\}$ |
| $2,2,2,2,2,2$ | $\{0,6\},\{1,3\},\{2,4\},\{5,11\},\{7,9\},\{8,10\}$ |

Reverse the merges by splitting the corresponding independent sets. Putting those sets in the original parts realizes every required edge of $I$.

## Three candidates suffice

For $n\le11$ the complete graph is admissible. Suppose $n\ge12$. Each $I$-free multipartite graph has at least one part of size four or more since its truncated sum is at most eleven. If that sum is below eleven, splitting one singleton from such a part adds edges and raises the sum by one. Splitting a two-vertex part into singletons also adds an edge and preserves the sum. Each such split strictly increases the spectral radius of a connected graph by its positive Perron vector. A one-part graph on $n\ge12$ has spectral radius zero and cannot maximize.

At a maximizer there are thus $s\in\{1,2,3\}$ parts of size at least three and $11-3s$ singletons. For fixed $s$, the remaining vertices must be distributed as evenly as possible between the $s$ large parts. Indeed, the spectral radius is the unique positive root of $\Phi(x)=1$, where $\Phi(x)=\sum_i a_i/(x+a_i)$ decreases in $x$. For $x>0$ the summand is strictly concave in $a_i$. Moving one vertex from a larger part to one smaller by at least two strictly increases $\Phi(x)$ and hence its root. All three resulting graphs are admissible by the embedding criterion.

Write $H_s=K_{11-3s}\vee T(n-11+3s,s)$ for these candidates. For $12\le n\le22$, the following rational numbers $x$ separate their spectral radii. Substitution gives $\Phi_{H_s}(x)>1$ for the displayed winner and $\Phi(x)<1$ for both other candidates.

| $n$ | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $x$ | $10$ | $21/2$ | $11$ | $117/10$ | $61/5$ | $51/4$ | $40/3$ | $279/20$ | $73/5$ | $61/4$ | $63/4$ |
| Winning $s$ | 1 | 1 | 1 | 1 | 1 | 2 | 2 | 2 | 3 | 3 | 3 |

## Comparison at every larger order

For $n\ge23$, set $x=2n/3+1$. The benchmark Rayleigh bound in Lemma 2.2 of the manuscript gives

$$
\lambda_1(H_3)=\lambda_1(J_n)\ge 2n/3+5/3-10/(n+5/2)>x.
$$

For $H_1$, clearing the positive denominators in $\Phi_{H_1}(x)<1$ gives $P_1=x^2-7x-8(n-8)>0$. For $H_2$, let $m=(n-5)/2$. Concavity gives $\Phi_{H_2}(x)\le 5/(x+1)+2m/(x+m)$ even when $m$ is a half-integer. This upper bound is less than one exactly when $P_2=x^2-(4+m)x-6m>0$. Writing $d=n-23\ge0$ gives

$$
9P_1=4d^2+82d+292,\qquad
18P_2=2d^2+35d+8.
$$

Thus both competing roots are strictly below $x$ at every such order.
