# Direct rational rank calculation

Run the verifier with Python 3.8 or later and a Git checkout containing the frozen commit.

```sh
python3 direct_rank.py --repo "$(git rev-parse --show-toplevel)" --all-erasures
```

The verifier reads five SHA-256-pinned Lean files from Git at `0cd09ee741e400dbb8fa2f08b53485259d3eca32`. It uses the Python standard library and writes its results to standard output.

It starts with the 21 six-dimensional generators, applies each to all three factors of the exterior cube, and restricts to the 14 primitive basis vectors. The quaternionic action and three last split generators complete the 24 two-forms. All 262 signed nonzero entries agree with the frozen pair table. The weight identity holds for all 9,072 generator and coordinate-pair choices. Reversing the partner signs breaks 262 identities. [Six-dimensional generators and their lift](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/Literal.lean#L23-L71) · [Split entries](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/SplitDefs.lean#L8-L19) · [Weight identity](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/WeightCert.lean#L10-L15)

Wedging every two-form with all coordinate pairs gives 9,072 quartic rows and 85,150 nonzero entries. The verifier indexes the exterior basis by integer subset masks and reduces the rows from scratch. When two rows have the same leading coordinate, it cancels that coordinate by multiplying by nonzero integers and subtracting; division by a common divisor keeps the coefficients small. These operations preserve the row span over the rationals and the complex numbers. The surviving rows have distinct leading coordinates and therefore have rank **8,036**. This calculation uses no emitted basis, factor, owner or pivot table.

Erasing the columns involving coordinate 21 or 27 gives rank **7,416** in each projection. With `--all-erasures`, the verifier repeats the rank calculation for each of the 28 individual coordinates. Every projection gives 7,416. The original quartic span therefore loses 620 dimensions under each coordinate erasure. These results concern the listed coordinate directions in the split model. [Frozen rank table](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/paper.tex#L143-L164)
