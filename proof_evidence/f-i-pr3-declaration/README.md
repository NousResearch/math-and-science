# F I private declaration comparison

The archived F I paranoid replay identifies the private theorem `F4Sp3Sp1InstantonComplex.RelQ.val_enrich` when lean4lean reports deep recursion and con-leche and con-ron report exhausted fuel. [Archived F I transcript](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/F-I-paranoid.log)

[PR #3](https://github.com/NousResearch/math-and-science/pull/3) changes the private proofs of `small` and `val_enrich` and introduces `enrich_cons`. The two workspaces generated here isolate those declarations. They copy their source bytes along with the definitions of sparse-row evaluation, the ordering key and row enrichment. A public wrapper applies the private theorem to its original arguments. The Challenge declares the wrapper at the same type, and its only proof placeholder is in the Challenge.

Both generated environments use the original toolchain, Lake configuration, dependency manifest, allowed axioms and nanoda setting. The generated root imports two Mathlib modules. The wrapper is the only configured comparator target. These focused runs address the reported declaration. Testing the full F I theorem requires its 241-module solution closure.

## Reproduction

Use a clone of `NousResearch/math-and-science` with the original commit and the pinned PR head available. The second command creates a new directory. Run the comparator from each generated workspace under Linux with Lean 4.35.0 and bubblewrap available.

```sh
git fetch origin refs/pull/3/head
python3 prepare.py /path/to/math-and-science /tmp/fi-private-comparison
(cd /tmp/fi-private-comparison/original && lake comparator --paranoid)
(cd /tmp/fi-private-comparison/pr3 && lake comparator --paranoid)
```

A copy of the changed file from the pinned PR can be supplied with `--pr-file`. The script verifies its Git blob before use. The two binding JSON files record the source commits, Git blobs, SHA-256 digests, half-open byte and Unicode character offsets in the full tracked sources, and byte offsets in the generated files. Every generated project file also has its own SHA-256 digest.

## Observed results

| Source | Check | Result |
|---|---|---|
| Original | Bundled `lean4lean --import` on the captured solution | Exit 1 after 5.37 s. Deep recursion at the copied private `val_enrich`. |
| Original | Bundled `con-ron` on the same export | Exit 3 after 22.30 s. Verified `whnfCore` exhausted its fuel at `val_enrich`, fold position 1482. |
| Original | Bundled `con-leche` on the same export | Exit 3 after 41.04 s. Verified `whnfCore` exhausted its fuel at the same declaration and fold position. |
| Original | Stock `lake comparator --paranoid` | Built and exported both roots. Nanoda accepted. The local operator interrupted the run during Lean paranoid after 817.92 s total to relieve memory pressure. |
| PR #3 | Stock `lake comparator --paranoid` | Exit 0 after 18.28 s. Nanoda, Lean paranoid, lean4lean, con-leche, con-ron and Lean default accepted. |

The two sandboxed Challenge exports had identical bytes. The original and PR solution exports contained 4,674,477 and 1,900,945 bytes respectively. Each extra checker invocation on the original used the SHA-256 recorded from the stock comparator's active checker input. A separate sandboxed re-export reproduced that SHA-256. [Export hashes and root lists](exports.json)

To repeat the three direct checks, run `lake env leanexport Main --` followed by the exact roots in `exports.json` inside the generated original workspace. Redirect its output to `original-Main.ndjson` and verify its hash before invoking the bundled checkers.

```sh
lean4lean --import original-Main.ndjson
con-ron original-Main.ndjson
con-leche original-Main.ndjson
```

The original direct checkers ran with a 900 MiB outer memory cap for lean4lean and 1000 MiB for the two verified checkers. All three returned their own explicit diagnostic. The operator stopped the original stock invocation with SIGTERM while its earlier Lean paranoid process was active and the guest reported full memory pressure near 60%. Its shell status 143 records that local stop. The three independent direct checker exits above give the observed rejection evidence for the original declaration. Both normal comparator transactions reused local build products. Their elapsed times have different cache and scheduling histories and do not measure proof speed.
