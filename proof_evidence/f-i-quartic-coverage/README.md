# F I quartic row coverage and rank

An exact-integer replay verifies that the 9,072 quartic rows in the released F I workspace span a space of dimension **8,036** over the rationals and over the complex numbers. It also verifies the two distinguished pivot counts used in the relative-rank bound. The full F I theorem has additional analytic, representation-theoretic and complexification steps. This receipt covers the finite algebra in the row, pivot and owner predicates. Its Lean stage evaluates the original table generator. A full six-kernel comparator run is a separate check. [Frozen coverage lemma](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticCover.lean#L21-L35) · [Frozen rank argument](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticRankFromRows.lean#L7-L23)

## Reproduce

Use Python 3.8 or later, Git, and the original Lean 4.35.0 toolchain in a checkout containing commit `0cd09ee741e400dbb8fa2f08b53485259d3eca32`. Run from this directory.

```sh
python3 replay.py --repo "$(git rev-parse --show-toplevel)" --negative-controls
```

The driver verifies the SHA-256 digests of the thirteen frozen modules in the receipt. It copies executable definition ranges verbatim into a temporary Lean file and supplies their basic scalar and row type aliases. Lean generates the original four lookup arrays and the ownership array, builds the original depth-16 lookup trees, and reads each entry back. The emitted tables occupy 1,904,864 bytes with SHA-256 `b775a456c16303c6b6c85366af12ff14482b5aa908bc3592b9840d65fea2a5ef`. The replay removes its temporary files when it finishes. [Frozen table generator and decoder](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticWitness.lean#L9-L55)

## What the certificate establishes

The input is 24 literal integer two-forms $\omega_g$ on 28 coordinates. For each $i<j$ the Python checker forms $r_{ijg}=e_i\wedge e_j\wedge\omega_g$ independently. Repeated exterior coordinates vanish, and the parity of sorting four indices gives the sign. These $24\binom{28}{2}=9,072$ rows have 85,150 nonzero integer entries in total. [Frozen pair data and coefficient convention](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/SplitPairRows.lean#L8-L45)

Write $b_j$ for the decoded basis rows. The checker compares sparse integer maps to establish $d_n r_n=\sum_j f_{nj}b_j$ for every $n$, with $d_n>0$ and every index $j<8036$. This proves inclusion of the raw-row span in the basis-row span. For each $j$ the owner table supplies one raw row whose last coefficient is $f_{nj}\ne0$ and whose other indices are strictly smaller. Induction on $j$ expresses each $b_j$ in the raw-row span. Finally, the least nonzero coordinate of each $b_j$ is its claimed pivot, and the pivots strictly increase. In any nonzero linear dependence, the first participating pivot would have a nonzero coefficient that no later row could cancel. Thus the $b_j$ are independent. All three arguments hold over either field. [Frozen owner test](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticOwners.lean#L4-L17)

| Pivot contains | Count |
|---|---:|
| Neither 21 nor 27 | 6,820 |
| 21 only | 596 |
| 27 only | 596 |
| Both | 24 |

Each distinguished coordinate therefore occurs in 620 pivots. The frozen filtered argument uses this count to obtain the lower bound $\binom{27}{3}-620=2305$. The longest decoded basis row has 189 entries against a cap of 192. The longest factor row has 108 entries against a cap of 112. The maximum multiplier is 120. The four negative controls alter a signed factor, a pivot, a row multiplier and an owner. Each fails its corresponding algebraic check. [Frozen pivot predicate](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticPivots.lean#L6-L11) · [Filtered bound](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticFiltered.lean#L13-L24)


## Independent generator reconstruction

The [direct-rank check](DIRECT-RANK.md) constructs the two-forms from the six-dimensional generators and performs fraction-free elimination without reading the five witness tables. It gives the same full rank of 8,036. Erasing each of the 28 coordinates separately gives rank 7,416 in all 28 cases. This second computation also checks the 9,072 weight identities from the original generator matrices.

The [real-coordinate evaluation](../f-i-real-dimensions/README.md) reconstructs the six dimension clauses from the frozen Challenge. The [all-covector argument](../f-i-real-bridge/README.md) identifies its complexified generators with the same split ideal, propagates the coordinate ranks, and deduces exactness, a quadratic middle map and existence of the uniform gap.

A [separate triangular relation replay](triangular/README.md) reconstructs FourSyz.T, checks all 9,072 tests and identifies the full space of 1,036 relations. It also recovers the original source generator output from its compiled module.
