# The unrestricted maximum at order twelve

Among all simple 12-vertex graphs containing no icosahedron as a subgraph, the unique graph with maximum adjacency spectral radius, up to isomorphism, is an eight-vertex clique joined to an independent four-set. Its radius is $(7+\sqrt{177})/2$. The sufficiently-large-order theorem and its threshold are separate questions. [Frozen theorem](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/spectral_turan_icosahedron/paper.tex#L103-L135)

**Spectral cutoff.** Write $H=K_8\vee\overline K_4$. The icosahedron has independence number three, so the four independent vertices of $H$ cannot all receive vertices of an embedded icosahedron. The positive eigenvector constant on the two parts gives $\lambda^2=7\lambda+32$. At $203/20$ this polynomial has value $-11/400$, so $\lambda>203/20$ and $\lambda^2>103$. A disconnected 12-vertex graph has maximum degree at most ten. For a connected graph $G$ with $m$ edges, each row sum of $A(G)^2$ is $\sum_{v\sim u}d(v)\le 2m-d(u)-(11-d(u))=2m-11$, since every nonneighbor other than $u$ has degree at least one. Thus $\rho(G)\ge\lambda$ implies $m\ge58$. Its complement has at most eight edges. [Frozen icosahedron and containment convention](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/spectral_turan_icosahedron/lean/Challenge.lean#L9-L28)

**Complement search.** At order twelve the icosahedron $I$ embeds in $G$ exactly when $\overline G$ embeds in $\overline I$, since an injection between the vertex sets is a bijection. Start with the empty complement. From every isomorphism class at edge count $j$ add one edge in every possible way. Every graph at edge count $j+1$ occurs, as deleting any of its edges gives a graph from the preceding level. Pool candidates by the multiset of degrees together with each vertex's list of neighbor degrees. Within a pool discard a candidate only after finding an explicit edge-preserving injection into a representative. Equal edge counts imply that this injection is an isomorphism. An injection on the nonisolated vertices extends to a bijection on all twelve vertices. The same backtracking search, without the equal-degree restriction, tests embedding in $\overline I$.

| Missing edges | Classes examined | Classes excluding $I$ | Of these containing a missing $K_4$ |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 1 | 0 | 0 |
| 2 | 2 | 0 | 0 |
| 3 | 5 | 0 | 0 |
| 4 | 11 | 0 | 0 |
| 5 | 26 | 0 | 0 |
| 6 | 68 | 1 | 1 |
| 7 | 175 | 4 | 2 |
| 8 | 485 | 15 | 7 |

Every one of the twenty complements that exclude $I$ contains at least one of $K_4$, $K_{1,7}$, $K_2\vee\overline K_3$, or $K_1\vee C_4$. Each of these four patterns itself fails to embed in $\overline I$. A host whose missing-edge graph contains $K_4$ is a subgraph of $H$. Every proper subgraph has strictly smaller spectral radius by Perron–Frobenius, since $H$ is connected.

**Exact comparisons.** For each of the three other patterns $B$, form $A$, the adjacency matrix of the complete graph with the edges of $B$ deleted. The following vectors are constant on the indicated vertex groups. All coordinates of $203x-20Ax$ have the value shown, so $\rho(A)<203/20$. A host missing additional edges also satisfies this bound.

| Pattern $B$ | Groups, in vector order | Coordinates of $x$ | Value of each residual coordinate |
|---|---|---|---:|
| $K_{1,7}$ | Center, seven leaves, four outside | 18509, 45269, 46929 | 3007 |
| $K_2\vee\overline K_3$ | Two clique vertices, three independent vertices, seven outside | 36349, 45269, 51789 | 128387 |
| $K_1\vee C_4$ | Center, four rim vertices, seven outside | 40809, 45269, 57049 | 297367 |

Run `python3 check_order12.py` from this directory to check the graph classes, dispositions, and integer comparisons. The checker uses the Python standard library. Evaluating the released Lean definition with Lean 4.35.0 reproduced all 144 adjacency entries used here. An independent enumeration with nauty 2.9.3 `geng -q 12 0:8`, igraph 1.0.0's built-in icosahedron and VF2 subgraph tests gave the same counts at every edge count. Exact fraction-free elimination independently verified positive definiteness of $203I-20A(G)$ for all ten non-$K_4$ cases. This finite certificate is external to the released Lean development.
