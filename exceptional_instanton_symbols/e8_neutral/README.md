# E VIII neutral quartic witness

The full solution export for `E8So16InstantonComplex.main_theorem` contains two integer tables used by `Neutral.leftOK` and `Neutral.rightOK`. The verifier decodes the compiled bodies of `E8So16InstantonComplex.Stream.source` and `E8So16InstantonComplex.Stream.tree`, including their generated `dataBlock` definitions. It checks the input bytes against SHA-256 `ad3b308042d3c4550debb66810488d3babbdc45406ba15db9cad3eada990b96b`. [Literal table definitions](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/StreamTree765.lean#L7-L18)

The source has 816 columns and the transpose has 3,872 strictly ordered row keys. Their 18,912 nonzero entries agree at every listed coordinate in both directions. Of these entries, 9,368 are −1 and 9,544 are +1. The checker decodes trie nodes and tips, lists, pairs, bounded finite indices and signed integers. It checks the tree lookup order, each finite bound and every signed coordinate sum. Changing the transpose coefficient at row 134481030, column 207 by one produces exactly one mismatch in each direction. [Trie lookup and entry tests](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/StreamCheckedTranspose.lean#L5-L24) · [Integer entry evaluation](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/SparseIntegerRows.lean#L3-L6)

## Exact ranks

Fraction-free integer row elimination gives rational rank **765** for the intact matrix. The same rank holds over the complex numbers because all minors are integers. Deleting coordinate `m` retains precisely those quartic row keys whose four base-128 digits all differ from `m`. [Deletion predicate and row spans](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/NeutralRowModel.lean#L22-L42)

| Deleted coordinate | Axes | Exact rank of the surviving rows |
| --- | ---: | ---: |
| 0–31 | 32 | 730 |
| 32–63 | 32 | 758 |
| 64–95 | 32 | 764 |
| 96–127 | 32 | 758 |

As a second arithmetic check, the verifier eliminates the original columns in reverse order over the prime field with 65,521 elements, using the largest physical row key as each pivot. The intact rank and the ranks for all 128 deletions agree with the rational calculation on the transpose.

The source's `Neutral.full` identifies the intact row-span rank with `qRank false W`. Its `Neutral.live_le` gives a lower bound on `axisRank m W` from the surviving rows. The three representative axes `a`, `b`, `c` are 0, 127, 95. Their row ranks give 765 = 730 + 35, 765 = 758 + 7 and 765 = 764 + 1. These supply the three numerical inequalities used by `real_of_one_model` under those source identifications. [Neutral row-span statements](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/NeutralRowModel.lean#L30-L61) · [Representative axes and hypotheses](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/NeutralAxisModel.lean#L22-L35) · [Index decoding](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/XorCoordinates.lean#L14)

The 816 retained columns lie in the same physical row coordinates as the full weight-filtered matrix. Their intact rank equals the full rank, so the two column spans agree. Applying the same coordinate deletion to both spans gives the exact values of `axisRank m W` in the table for this neutral weight. The supporting deduction identifies the rows and columns before using their ranks. [Coordinate-projection proof](axis-rank-proof.md)

The physical quotient admits a second calculation directly from the 120 split isotropy forms. `e8_neutral_physical.py` enumerates every two-coordinate wedge factor and retains every generator column of weight $(2,2,2,2,2,2,1,1)$. Wedge signs in increasing mask order give 816 columns, 3,872 nonzero rows and 18,912 signed entries. Exact integer elimination gives rank 765. Deleting the physical four-tuples that contain each coordinate yields ranks 730 for axes 0–31, 758 for 32–63, 764 for 64–95 and 758 for 96–127. After reordering both the exterior tuple and source wedge-pair orientations into Lean’s index order, all 18,912 signed entries agree byte for byte with the exported table. The calculation uses the frozen split representation and the full quartic ideal generators. It independently recovers all 128 values of `axisRank` at this weight. [Definition of the physical rank](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/NeutralAxisModel.lean#L7-L12) · [Full quartic construction](../e8_quartic.md)

Run `python3 ../e8_neutral_physical.py` from this directory with the packaged E VIII Lean source tree available. The output is recorded in `physical-ranks.json`.

## Reproduction

Python 3.11+ and its standard library suffice. For the numerical replay, the bundled `coordinates.tsv.gz` contains the 18,912 sorted nonzero triples as 305,140 bytes of TSV compressed to 69,870 bytes. Its SHA-256 is `4aa08f4062569bc3f91ab50760efd4ab34260dc0ef7f3d3eec0abc706deeb6a3` compressed and `322888393048c974ae1fab6bb3a596b90c727f33a272bc7836221a70506a4f78` decompressed. The following command verifies both hashes and recomputes the intact and deleted-axis ranks from those coordinates.

```bash
python3 check_matrix.py --coordinates coordinates.tsv.gz
```

The full-export mode separately decodes and compares both literal trie definitions and runs the perturbation control. `full-export.json` records the results, including one rank per axis and the checksum of the sorted nonzero integer coordinates. The complete export can be reconstructed from the frozen workspace using the release toolchain and the comparator's export roots. [Frozen E VIII workspace](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex) · [Full export replay](https://github.com/NousResearch/math-and-science/pull/107)

```bash
python3 check_matrix.py /path/to/solution.ndjson
# A locally compressed copy can also be streamed.
zstd -qdc /path/to/solution.ndjson.zst | python3 check_matrix.py -
```

The optional `--write-coordinates NEW_FILE.tsv.gz` in full-export mode writes the canonical triples with a zero gzip timestamp. The rank-only mode uses the bundled table as its numerical input.
