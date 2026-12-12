# Full F I theorem with the Part1 and RelQuarticCover repairs

On macOS arm64, Lean 4.35.0's Lake declaration comparator matched the original Challenge type of `F4Sp3Sp1InstantonComplex.main_theorem` to its full combined Main export. The candidate passed Lake's axiom check with `Classical.choice`, `Quot.sound` and `propext` permitted. The command exited 0 in 195.584 seconds. Peak process RSS was 1,455,587,328 bytes under a 3 GiB RSS/footprint guard. The receipt records the exact release binary, comparison driver, input digests and transcript. This check establishes the statement and axiom policy. Each proof kernel has its own acceptance result. [Frozen Challenge](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/Challenge.lean#L220-L249)

| Raw export | Bytes | SHA-256 |
|---|---:|---|
| Frozen Challenge | 148,663,537 | `cb924bb6b5ac40e0d3ff9ebd11dab9d2ad4f0edc86964e198fbe19b7d8921367` |
| Combined Main | 550,471,644 | `4c8445c46d5fe08c7befd540ab5f8df3b2abdacac17e87f747660d9f6d41a4cd` |

## Which proof appears in Main?

The two source files recorded for the combined build are `FourSyzygyPart1.lean` from PR #122 (SHA-256 `963178a2e087490aeedc5255f0affbe48a2977f520c23c9bbe67acc6819684fb`) and `RelQuarticCover.lean` from PR #3 (`b0e809157b26f373b014c1fa74c64c994fd00955f06429f2e593283e5e794a08`). The original RelQuarticCover source at frozen main was `18b958bb243de0a12b0b8358fd2533e0c6e4202cf2b6a6f6d553252387c6e67d`. [PR #122 source](https://github.com/docxology/math-and-science/blob/4d0abf3bd1102550dbd0352a34855c6539533806/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean) · [PR #3 source](https://github.com/NousResearch/math-and-science/blob/8a69f727c82956ed844b17b0c5f9137ded4dc877/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticCover.lean#L8-L28) · [Original source](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticCover.lean)

The independent reader starts from the actual theorem records for `RelQ.val_enrich`, `RelQ.small` and `RelQ.enrich_cons` in three hash-bound exports. It recursively fingerprints the type and proof expression DAGs with constructor tags, full constant names, universe arguments, de Bruijn indices, binder information, literals and projection fields. Export-local indices are resolved before comparison. Named constants are references to the named declaration. The reader checks all three private theorem values individually.

The full combined export matches the intact PR #3 export for the types and proof values of all three declarations after ignoring the display names of bound variables. `val_enrich` has different display names across exports, and its binder-name-sensitive hashes are retained in the receipt. The frozen original contains the same types for `small` and `val_enrich` with different proof values, and lacks the PR #3 helper `enrich_cons`. This distinguishes the replacement from the original even though `val_enrich` keeps the same declaration name and statement.

## Reproduction

The native check needs the pinned macOS Lean release and the archives bound in `result.json`. The declaration reader uses Python 3.11 or newer. Both workflows use GNU tar as `gtar` and `zstd`. Their temporary decompressed inputs are removed at exit.

```sh
python3 replay.py full-part1-comparison-inputs.tar.zst combined-full-solution.ndjson.zst \
    CompareFocused.lean /path/to/lean-4.35.0/bin/lean /tmp/fi-combined-replay
python3 bind_proof.py intact-declaration-artifacts.tar.zst combined-full-solution.ndjson.zst \
    > /tmp/fi-combined-proof-binding.json
cmp proof-binding.json /tmp/fi-combined-proof-binding.json
```
