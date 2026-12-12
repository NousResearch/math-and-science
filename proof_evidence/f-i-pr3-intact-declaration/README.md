# F I intact private declaration replay

Both frozen workspaces built `Lemmas.RelQuarticCover` and its complete 35-module local import closure. The export targets the actual private theorem `_private.Lemmas.RelQuarticCover.0.F4Sp3Sp1InstantonComplex.RelQ.val_enrich`. The original module produced a 239,368-byte `.olean`; the proposed repair produced 228,096 bytes. The two Git trees differ in one of 254 tracked project files. [Original source](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/RelQuarticCover.lean#L9-L13) · [PR #3](https://github.com/NousResearch/math-and-science/pull/3)

| Input and operation | Observed result |
| --- | --- |
| Original private declaration, `lean4lean --import` | Exit 1, kernel deep recursion at `RelQ.val_enrich`. |
| Original private declaration, verified con-leche and con-ron, one worker each | Both exit 3 with `whnfCore` fuel exhausted at `RelQ.val_enrich`, fold position 1,587. |
| Original export as the reference, repaired export as the solution, `lake comparator --paranoid` | Exit 0. Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron all accepted. A second configured nanoda invocation also accepted. |

The original failures identify checker limits on the compiled proof. The repaired transaction checks the declaration's type against the original export, its allowed axioms and its proof dependencies. The main F I conjunction has a 241-module local import closure and a separate comparison scope. The recorded build also compiled the intact common `weight_pair_cert` in 294 seconds. The initial cache contained 21 of the 35 focused project modules. A separate release CLI probe briefly shared the guest during WeightCert compilation. The build unit accounting excludes its usage. `result.json` records source and binary identifiers, exact commands, resource limits, compiled module and export sizes, raw transcript digests, and build resource peaks. `source-blobs.json` records both revisions' Git blob identities.

## Reproduction

Use the release AArch64 Linux Lean 4.35.0 toolchain, bubblewrap 0.12.0 and the mathematics packages pinned by each `lake-manifest.json`. In Bash, set `ORIGINAL` and `PR3` to each initialized F I workspace directory, `TOOLCHAIN` to the release and `RECEIPTS` to this directory. Set `EXPORTS` to a writable output directory. Use absolute paths. The original and candidate Git revisions are `0cd09ee741e400dbb8fa2f08b53485259d3eca32` and `8a69f727c82956ed844b17b0c5f9137ded4dc877`.

```bash
set -euo pipefail
export PATH="$TOOLCHAIN/bin:$PATH" LEAN_NUM_THREADS=1
mapfile -t roots < "$RECEIPTS/export-roots.txt"
for variant in original pr3; do
  dir="$ORIGINAL"
  if [[ "$variant" == pr3 ]]; then dir="$PR3"; fi
  (cd "$dir" && lake build +Lemmas.RelQuarticCover)
  (cd "$dir" && lake env leanexport Lemmas.RelQuarticCover -- "${roots[@]}") > "$EXPORTS/$variant.ndjson"
done
(cd "$EXPORTS" && sha256sum -c "$RECEIPTS/exports.sha256")
(cd "$PR3" && lake comparator --config "$RECEIPTS/single-theorem.json" \
  --challenge-from-export "$EXPORTS/original.ndjson" --solution-from-export "$EXPORTS/pr3.ndjson" --paranoid)
```

The direct original commands follow. Each returns its diagnostic independently. The actual runs used a read-only bubblewrap sandbox around these commands and imposed 4 GiB memory plus 1 GiB swap per checker. The complete sandbox arguments are in `result.json`.

```bash
"$TOOLCHAIN/bin/lean4lean" --import "$EXPORTS/original.ndjson"
"$TOOLCHAIN/bin/con-leche" --verified --jobs=1 "$EXPORTS/original.ndjson"
"$TOOLCHAIN/bin/con-ron" --verified --jobs=1 "$EXPORTS/original.ndjson"
```
