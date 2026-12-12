# The F I triangular quartic relations

The frozen `FourSyz.T` table gives **1,036 independent integer relations** among the 9,072 quartic rows. These relations generate the full relation space over the rationals and the complex numbers. Its 8,036 unmarked rows form a basis of the quartic span. This calculation verifies the triangular table used by `FourSyz.test`. The adjacent `RelQ` certificate uses other tables to establish the filtered quartic bound. The full F I Lean theorem has additional obligations. [Original table generator](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyTable.lean#L6-L55) · [Boolean test and span argument](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyReplay.lean#L16-L40)

| Test domain | Indices | Free rows | Relations | Total terms in relations | Longest relation |
|---|---:|---:|---:|---:|---:|
| Full table | 0–9,071 | 8,036 | 1,036 | 36,656 | 240 at 7,427 and 7,428 |
| `FourSyz.part1` | 2,016–3,023 | 949 | 59 | 3,142 | 139 at every index from 2,169 through 2,180 |

The 24 × 42 cases of `part1` therefore add 949 dimensions to the span of the preceding rows. A zero table entry marks a free row. For each populated entry, its leading coefficient is nonzero, all other indices are strictly smaller and the full signed combination vanishes in every increasing four-coordinate tuple. The longest decoded relation fits the source's 256-term bound. [Frozen Part 1 statement](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean#L3-L5)

## Construction and rank

The 24 two-forms supply 672 cubic rows $e_j\wedge f_g$. Rational elimination records 28 independent cubic relations. Wedging each with each of the 28 coordinate covectors produces 784 independent quartic relations. Commutativity $f_g\wedge f_h=f_h\wedge f_g$ supplies another 276 independent relations. The two spans together have dimension 1,036, so their intersection has dimension 24. The replay uses exact rational arithmetic and the source ordering $24\bigl(\binom j2+i\bigr)+g$ for $i<j$. It clears each relation's denominators and reconstructs every packed integer in order. [Wedge-row indexing](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyAnti.lean#L12-L16)

The largest indices of the 1,036 table relations are distinct. Taking the largest participating index in a purported linear dependence proves their independence. Solving each relation for its largest row shows by induction that all 9,072 rows lie in the span of the 8,036 free rows. Independent elimination directly on the free quartics modulo the prime 101 returns 8,036 pivots, certifying a nonzero integer minor of that size. This proves the matching lower bound over characteristic zero. Rank-nullity gives the full relation dimension $9072-8036=1036$.

## Reproduce

From this directory in the evidence checkout, run the following with Python 3.9 or newer and Git. Supply a repository checkout containing the stated frozen commit. The command regenerates the entire table from its 24 two-forms, compares it byte for byte with the included literal and validates the rank. It also invokes the sibling `direct_rank.py` to reconstruct the two-forms from the six-dimensional input matrices and verify the same relations through that independent route.

```sh
python3 -B replay.py --repo /path/to/math-and-science
```

The negative controls alter the leading index, introduce a forward reference, delete the relation at row 2,160, and independently change its leading coefficient from 4 to 5. The deleted relation makes the enlarged free set dependent modulo 101. The altered coefficient leaves ten nonzero exterior coordinates. The default replay used about 60 MB on the recorded native run. Add `--lean /path/to/lean` to elaborate the frozen `syzTable%` generator and evaluate the original Boolean `test` body on all 9,072 inputs with Lean 4.35.0. The native evaluator produced the same integers and passed every Boolean test. This optional step uses more memory.

The single stored table is `four-syzygy-table.tsv.gz`, with compressed SHA-256 `05c7fdd39eba30b35acace3b697621e40705ec7028e644fe77749c7035c8b9a1`. The decompressed table is 358,089 bytes with SHA-256 `06a277c85cb3da9db54114af9afeee2e4d779304c530e01f48d95a4efa0de00d`. The canonical sparse TSV lists positive packed values as `index<TAB>value`, in ascending index order. All unlisted positions are zero.

The original `Lemmas.FourSyzygyTable.olean` supplied another copy of the literal for comparison. `DumpFour.lean` reads the named definition directly with Lean's compiled-module reader, checks the full `LUT.tip` and `LUT.fork` constructor names, validates each fork midpoint and emits the same TSV. The original module is 1,350,760 bytes and has SHA-256 `1fb2bddd44632f79e1df2d56f9a50548f5a521de8c6f36c0a8b5418662550e9c`. A matching native installation can repeat the extraction as follows. The evidence directory holds the extractor and the frozen F I project supplies the compiled module.

```sh
lean --run /path/to/triangular/DumpFour.lean /path/to/FourSyzygyTable.olean /tmp/four-syzygy.tsv
```

The `provenance.json` file identifies the original artifact and tools. The `receipt.json` file records the regenerated ranks, test results and source pins. The `numeric-result.json` file records the separate check using the six-dimensional generators.
