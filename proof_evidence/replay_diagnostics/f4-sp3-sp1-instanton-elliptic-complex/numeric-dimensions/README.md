# F I numeric dimensions and the original Main build

An independent verified con-ron run accepted all 61,611 declarations in the full dependency export for `F4Sp3Sp1InstantonComplex.numeric_dims`. In order, the six real dimensions in the theorem are 21 for the Sp(3) subspace, 24 for the combined Sp(3)Sp(1) subspace, 354 for Q2, 588 for the Sp(3) contribution to W3, 644 for W3 and 2,632 for Q3. The original module and all 41 of its local dependencies were compiled at `0cd09ee741e400dbb8fa2f08b53485259d3eca32`. [Theorem and proof](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/Dimensions.lean#L7-L15)

| Check | Input and result |
|---|---|
| Release native leanchecker | Replayed the compiled module against its imports, exit 0 in 2.805 s. |
| Release native leanchecker-paranoid | Replayed the same compiled module, exit 0 in 3.635 s. Both native configurations use the Lean kernel. |
| Release bundled lean4lean in direct module mode | Reported an incompatible compiled-module header, exit 1 before evaluating the target. |
| Lake permitted-axiom check | Accepted the exported target under Classical.choice, Quot.sound and propext in 125.112 s. |
| Independent con-ron | Accepted the 485,952,783-byte dependency export in verified mode with one worker, exit 0 in 172.388 s. |

The SHA-256 digest of the uncompressed export is `7c12ee1597a37c66961d4cb22b5940671e508c7c13efca12f63b826576219e73`. The complete checker outputs, module and executable digests, export-root digest, 42-module list, exact sandbox commands and timings are in `numeric-dimensions.json`. This is a scoped theorem replay. F I Main includes additional quartic and symbol-exactness obligations. [Main source](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Main.lean)

## Reproduce the dimension theorem

Use Bash, the Linux AArch64 release recorded in the JSON, and the frozen project's pinned dependencies. Set `RECEIPTS` to this directory and `TOOLCHAIN` to the extracted release, both as absolute paths. Starting at the root of the frozen checkout, run the following commands. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.35.0) · [con-ron source at the release pin](https://github.com/leanprover/con-ron/tree/dd8d8218892c871276b1e569d3decbb368bba1b6)

```bash
set -euo pipefail
export PATH="$TOOLCHAIN/bin:$PATH" LEAN_NUM_THREADS=1
cd exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex
lake build +Lemmas.Dimensions
lake env leanchecker --verbose Lemmas.Dimensions
lake env leanchecker-paranoid --verbose Lemmas.Dimensions
mapfile -t roots < "$RECEIPTS/numeric-roots.txt"
out=$(mktemp -d)
lake env leanexport Lemmas.Dimensions -- "${roots[@]}" > "$out/dimensions.ndjson"
printf '%s  %s\n' 7c12ee1597a37c66961d4cb22b5940671e508c7c13efca12f63b826576219e73 "$out/dimensions.ndjson" | sha256sum -c -
lake env lean --run "$RECEIPTS/CheckAxioms.lean" "$out/dimensions.ndjson" F4Sp3Sp1InstantonComplex.numeric_dims
con-ron --verified --jobs=1 "$out/dimensions.ndjson"
```

## Main build and the syzygy block

The original Main build had compiled 150 of its 241 local modules when it reached `Lemmas.FourSyzygyPart1`. That module verifies 1,008 finite test cases with a single proof. Its unmodified compiler invocation ran for 3,695.41 seconds, including 45 minutes of sustained paging at roughly 26.2 GiB resident plus swapped. During that interval, user CPU consumed 8.68% of one core, full guest I/O stalls consumed 48.02% of wall time and the compiler incurred roughly 7,564 major page faults per second. The observer sent SIGTERM. Lake reported compiler exit 143 and itself exited 1. The original proof and the full Main target remained undecided by this attempt. The separate dimension modules brought the checkpoint to 152 local modules. [Original finite proof](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean)

`original-part1-resource.json` describes the two decision thresholds, exact footprint range, resource measurements and source binding. The nonzero compiler log is in `original-part1.log`. Gzip-decompress `original-part1-pressure.jsonl.gz` to replay the 136 samples. The build-checkpoint JSON and compressed raw module logs record which original modules built successfully.

A separate proof applied the same `decide +kernel` to row 2169. This row has 139 coefficients, tied for the longest in Part1. Lean checked it in 22.607 seconds and produced the compiled artifact bound in `row-2169-pilot.json`. The largest of its three ten-second cgroup samples was 5,789,102,080 bytes, with zero swap in each sample. The result covers that row alone. From the same original workspace, reproduce it with `lake env lean --root="$RECEIPTS" -o "$out/Pilot.olean" "$RECEIPTS/Pilot.lean"`.


## Unchanged quartic projection lower bound

The source-exact build separately compiled the full 83-local-module import closure of `F4Sp3Sp1InstantonComplex.DelFour.d0Lower`. It proves that deletion at coordinate zero leaves rank at least 7,416 in the complex quartic space. The 43 new modules moved the original Main checkpoint from 152 to 195 of 241. The aggregate theorem compiled in 5.26 seconds, with an independently rehashed 26,240-byte module. Its frozen source SHA-256, all 83 compiled module digests, build command and raw transcript digest appear in `original-del-four-lower.json`; `original-del-four-lower.log` is the complete output. Reproduce it from the original project with `lake build +Lemmas.DelFour0Lower`. [Original lower-bound proof](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/DelFour0Lower.lean#L7-L18)

The Lean default and paranoid module checkers replayed the lower-bound module against its compiled dependencies in 2.887 and 2.864 seconds, respectively. The full build inventory in this directory records all 228 original local modules outside the 13-module dependency closure of Part1. Each compiled module has a verified digest. The one-file Part1 repair and its independently checked export are available in [PR #122](https://github.com/NousResearch/math-and-science/pull/122).
