# The unrestricted maximum at order thirteen

Among all simple 13-vertex graphs excluding the icosahedron as a subgraph, the unique graph of largest adjacency spectral radius, up to isomorphism, is $H=K_8\vee\overline K_5$. Its radius is $(7+\sqrt{209})/2$. The forbidden graph has independence number three. Any twelve vertices of $H$ contain at least four of its independent five-set, so $H$ excludes the icosahedron. [Frozen graph and containment definition](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/spectral_turan_icosahedron/lean/Challenge.lean#L9-L28)

**Cutoff.** The two-part eigenvector gives $\lambda^2-7\lambda-40=0$ for $\lambda=\rho(H)$. At $b=26821/2500$ the polynomial is $-1459/6250000$, and $b^2>114$. An icosahedron-free host with an isolated vertex has spectral radius at most the [order-twelve maximum](order12.md), strictly below $\lambda$. Otherwise each row of $A^2$ sums to at most $2m-12$ by the same degree argument. If $\rho(G)\ge\lambda$, then $m\ge64$, leaving at most fourteen missing edges.

**Search.** Generate isomorphism classes of missing-edge graphs by the [single-edge augmentation and exact isomorphism test](order12.md). Prune two types of classes before augmentation.

- For a host with adjacency matrix $A$, any positive vector satisfying $2500Ax<26821x$ coordinatewise gives $\rho(A)<b$. Starting from the ones vector and multiplying by $A$ supplies integer candidates for this test. Every descendant has a subset of the host's edges and inherits the bound.
- A missing $K_5$ makes the host a subgraph of $H$. The connectedness of $H$ makes the spectral inequality strict for every proper subgraph.

Each other class must have a witness that the icosahedron embeds in its host. Try each vertex as the unused vertex. On the remaining twelve vertices test whether the missing edges embed in the complement of the icosahedron. A successful injection extends to a bijection, so every edge required by the icosahedron is present. Keep these classes for the next augmentation, since deleting more host edges might destroy the embedding.

| Missing edges | Examined | Below rational bound | Missing $K_5$ | Embedding found |
|---:|---:|---:|---:|---:|
| 0–8 | 782 | 0 | 0 | 782 |
| 9 | 1,446 | 680 | 0 | 766 |
| 10 | 3,051 | 2,995 | 1 | 55 |
| 11 | 285 | 270 | 0 | 15 |
| 12 | 52 | 48 | 0 | 4 |
| 13 | 14 | 13 | 0 | 1 |
| 14 | 2 | 0 | 0 | 2 |

The sole surviving equality candidate is $H$. Run `python3 check_order13.py` beside `check_order12.py` to verify the calculation with the Python standard library. Independent generation with nauty 2.9.3 `geng -q 13 0:14` returned 738,997 classes before pruning. Checking this entire list with igraph 1.0.0's independently labeled icosahedron, VF2 subgraph search, and exact integer spectral inequalities gave the same winner. This proof concerns only order thirteen and is external to the released Lean theorem.

## Reproducing the independent enumeration

With nauty 2.9.3, python-igraph 1.0.0, and the repository's Lean 4.35.0 toolchain available, run the following command from this directory. The independent checker reads the original challenge from pinned Git objects, evaluates all 144 adjacency entries in Lean, verifies an isomorphism with igraph's named icosahedron, and checks both orders against graphs streamed from nauty.

```sh
python3 cross_check.py --repo "$(git rev-parse --show-toplevel)" --geng geng
```
