# Native comparison of the full F I theorem

Lake's comparison of `F4Sp3Sp1InstantonComplex.main_theorem` matched the original Challenge declaration type and verified that the narrowed Main export uses only the permitted axioms `Classical.choice`, `Quot.sound` and `propext` in the theorem's dependency closure. The command exited 0 in 202.975 seconds and reached 1,377,386,496 bytes of RSS. It ran on macOS arm64 with Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The comparison checks the full theorem's statement and axiom policy. Checking its proof terms in each independent kernel is a separate step. [Frozen theorem](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/Challenge.lean#L220-L249)

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| Original Challenge export | 148,663,537 | `cb924bb6b5ac40e0d3ff9ebd11dab9d2ad4f0edc86964e198fbe19b7d8921367` |
| Narrowed full Main export | 550,480,114 | `6450a591355ccf2dade1bf11c3093652050d2b6b45183ac1754244705c789b3b` |

The unmodified `CompareFocused.lean` driver calls the pinned Lake `compareAt` on the requested theorem and legal axiom names, checking the listed primitives, then calls `checkAxioms` on the candidate theorem. The JSON receipt binds the archives, raw inputs, runner, comparison driver, release binary and verbatim transcript. The private copies of both decompressed exports were removed after the run.

To reproduce from the two recorded archives on the same release, use Python 3.8 or newer, GNU tar as `gtar` and `zstd`. Supply paths to the Challenge archive and the narrowed solution's compressed NDJSON, the comparison source, the release `lean` binary, and an output directory.

```sh
python3 replay.py full-part1-comparison-inputs.tar.zst imports-main-fresh.ndjson.zst \
  CompareFocused.lean /path/to/lean-4.35.0/bin/lean /tmp/fi-import-replay
```
