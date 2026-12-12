# Replaying the intact E VIII neutral certificate

The comparison targets the named theorem `E8So16InstantonComplex.Neutral.leftOK` in `Lemmas.NeutralRowModel`. Both complete Lean projects have 275 tracked files under the frozen project directory. The repair changes only `src/Lemmas/NeutralRowModel.lean`. The original compiled module comes from the full E VIII project build. The candidate builds from the same source and unchanged dependency objects after invalidating every artifact of the changed module. [Frozen project](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex)

The original export returned exit 1 after 67.150 seconds with a deterministic kernel timeout at `Neutral.leftOK`. The candidate's intact module built in 23.125 seconds. Its export matched the original declaration type and passed Lake's permitted-axiom check. The same release `lean4lean --import` then returned exit 0 and reported 811 checked declarations. Each check replays the five original band certificates. The complete stdout/stderr and commands from both runs, source and binary identifiers, export hashes, compiled-module hashes and timings are in this directory.

Use the release Lean 4.35.0 AArch64 Linux toolchain and the pinned project packages. Set `ORIGINAL` and `CANDIDATE` to the two initialized Lean project directories, `TOOLCHAIN` to the unpacked release, `RECEIPTS` to this directory and `EXPORTS` to a writable output directory, all as absolute paths. The source SHA-256 values are `29cc1645da4d97d3da693995bd603210ce392475ef72decd2f57ea39dd9fb34d` and `fb02caf8252ed3c00c57a6c4ea0db003101032920f33587e185d4d70a45b9896`. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.35.0)

```bash
set -euo pipefail
export PATH="$TOOLCHAIN/bin:$PATH" LEAN_NUM_THREADS=1
mapfile -t roots < "$RECEIPTS/export-roots.txt"
for variant in original candidate; do
  dir="$ORIGINAL"
  if [[ "$variant" == candidate ]]; then dir="$CANDIDATE"; fi
  (cd "$dir" && lake build +Lemmas.NeutralRowModel)
  (cd "$dir" && lake env leanexport Lemmas.NeutralRowModel -- "${roots[@]}") > "$EXPORTS/$variant.ndjson"
done
(cd "$EXPORTS" && sha256sum -c "$RECEIPTS/exports.sha256")
lean --run "$RECEIPTS/CompareFocused.lean" \
  "$EXPORTS/original.ndjson" "$EXPORTS/candidate.ndjson" E8So16InstantonComplex.Neutral.leftOK
```

The comparison helper invokes the stock Lake routines for the challenge type, the permitted axioms and primitive constants. Run the two direct release checks independently to retain each exit status.

```bash
for variant in original candidate; do
  if "$TOOLCHAIN/bin/lean4lean" --import "$EXPORTS/$variant.ndjson"; then
    echo "$variant exit 0"
  else
    echo "$variant exit $?"
  fi
done
```

This replay exercises the named neutral certificate with its actual frozen dependencies. The full `E8So16InstantonComplex.main_theorem` has a separate export and checker history. [Frozen full-project checker transcript](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-VIII-paranoid.log#L249)

## Stock paranoid comparator on the repaired declaration

The complete stock transaction returned exit 0. Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron each accepted the candidate. Both configured nanoda invocations accepted. lean4lean reported 811 checked declarations, and each of con-leche and con-ron reported 814 accepted declarations in verified mode. These are the counts each checker printed for the same candidate export. The complete stdout/stderr is in `paranoid.log`. The receipt `paranoid.json` records the exact exports, original configuration adapted to the named declaration, binary hashes, runtime and resource peaks. The exercise compares the candidate against the original theorem type.

```bash
(cd "$CANDIDATE" && lake comparator --config "$RECEIPTS/single-theorem.json" \
  --challenge-from-export "$EXPORTS/original.ndjson" \
  --solution-from-export "$EXPORTS/candidate.ndjson" --paranoid)
```

The [three minimal controls](minimal-controls/cases) use the same closed predicate, hypotheses and target theorem. The original assembly and a change limited to the final empty-tail proof each produce the same deterministic timeout. The parametric assembly passes. Run `python3 minimal-controls/cases/replay.py /path/to/lean-4.35.0/bin` from this directory. The [matrix replay in PR #106](https://github.com/NousResearch/math-and-science/pull/106) separately checks the numerical contents of the bands.

The full solution export has a separate [comparator record](https://github.com/NousResearch/math-and-science/pull/107). The evidence here covers the named declaration with all its actual proof dependencies.

A second run on macOS arm64 used the same two Linux-generated exports and the release macOS `lean4lean` executable. The original timed out at the same declaration in 67.228 seconds. The candidate checked 811 declarations and exited 0 in 67.034 seconds. [macOS receipt and logs](macos-arm64/result.json)
