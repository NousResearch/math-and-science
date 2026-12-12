# Full F I Main build and comparison

The project built all 241 local modules reachable from Main with one source change to the frozen F I project, the Part1 repair in this PR. The build reused 228 compiled modules whose original sources and compiled hashes were verified, plus the independently checked repaired Part1 module. Lake then built the 12 remaining modules, including Main. The SHA-256 of the resulting Main.olean is `ce4535682c7fe755f050216a717b8df991b606cffa8a2e8320e34eca3003ccea`. The unchanged 83-module deletion lower bound has separate default and paranoid Lean module receipts. [Original source and lower-bound evidence](https://github.com/NousResearch/math-and-science/tree/dfc113a1f60cceffab6321df8134bfb2e0342313/proof_evidence/replay_diagnostics/f4-sp3-sp1-instanton-elliptic-complex/numeric-dimensions)

Lake's type and axiom checks matched the complete `F4Sp3Sp1InstantonComplex.main_theorem` with the unmodified repository Challenge in 177.483 s. The reference for this comparison is the actual [frozen Challenge](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/Challenge.lean). It differs from the small reference fixture that tests only the Part1 statement. The full comparison allowed Classical.choice, Quot.sound and propext. The Part1-only project retains the frozen version of the separate private proof changed by [PR #3](https://github.com/NousResearch/math-and-science/pull/3).

| Input | Bytes | SHA-256 |
|---|---:|---|
| Frozen Challenge export | 148,663,537 | `cb924bb6b5ac40e0d3ff9ebd11dab9d2ad4f0edc86964e198fbe19b7d8921367` |
| Part1-repaired Main export | 550,480,114 | `2071a2cafde9a399500df642e6d7e3e431fc26f14223122c25c39b206ec1b84f` |

The build receipt binds all 241 compiled modules. The compressed log archive contains the 12 commands that built on the 229 verified cached modules. The comparison receipt records the actual export commands, source hashes, output hashes and type comparison. The export log files are empty because the structured export was captured on standard output.

## Complete stock comparator on the Part1-only Main

The standard Linux paranoid comparator ran all seven invocations on the complete 550,480,114-byte Part1-only solution. Its driver exited 1 after 14,065.441 seconds of wall time, including 2,089.819 seconds paused for two other recorded checks. The last driver diagnostic named lean4lean. [Terminal excerpt](full-lake-paranoid-excerpt.log) · [Complete compressed transcript](full-lake-paranoid.log.gz) · [Machine-readable commands, digests, timing and individual results](full-comparison.json)

| Configuration | Invocations | Result on this full export |
|---|---:|---|
| nanoda | 2 | Both accepted. |
| Lean paranoid | 1 | Accepted. |
| lean4lean | 1 | Reported deep recursion in the original private `RelQ.val_enrich` proof. |
| con-leche | 1 | Stopped individually after sustained paging. |
| con-ron | 1 | Stopped individually at the resource budget. |
| Lean default | 1 | Accepted. |

The two multi-worker checks that ended at resource limits have no kernel verdict. Con-leche ran for 1,700.366 seconds. During its final 900.644-second window, resident plus swapped memory stayed between 23.82 and 24.55 GiB. The guest spent 72.23% of that time stalled on I/O, and the checker incurred about 17,375 major page faults per second. Con-ron ran for 2,707.482 seconds and was still doing useful work when it reached its 45-minute budget. Its working set ranged from 19.24 to 21.07 GiB in the final 901.021 seconds. In both cases the monitor signaled only that checker and Lake continued. The raw driver prints a rejection when the subprocess exits after a signal.

The separate single-worker con-ron run on the same Part1-only bytes exhausted reduction fuel at the original `RelQ.val_enrich` helper after 418.893 seconds. With the PR #3 helper also applied, single-worker con-ron accepted all 67,014 declarations in the complete export. [Combined build and checker evidence](with-pr3/README.md)

## Which proofs the exports contain

The module build encountered Part1 through its imports. The full main theorem instead uses the relative quartic bound. A streaming scan of every interned name in the full export found no `FourSyz.part1`. The focused export contains its checked theorem. The whole-project checker therefore addresses a different declaration closure. [Frozen symbol bound](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/SymbolBounds.lean#L4-L8) · [Export name checks](solution-declarations.json)

The full Main export does contain the original private `RelQ.val_enrich` theorem. Verified con-ron checked the full export with one worker and exited 3 after 418.893 s with `fuel exhausted: whnfCore` at that theorem, fold position 64,616. The checker reported the same private declaration on the earlier, smaller original export. PR #3 changes that declaration. Its separate focused test passed all six Lake checker configurations. [Whole-export terminal diagnostic](full-con-ron-excerpt.log) · [PR #3](https://github.com/NousResearch/math-and-science/pull/3)

For any of the pinned exports, the following command reproduces the name-table inspection.

```sh
python3 check-export-scope.py "$EXPECTED_SHA256" < "$EXPORT"
```

## Reproduction

Use Bash, the pinned Linux arm64 Lean 4.35.0 release and the project's pinned dependencies. Set `RECEIPTS` to this directory, `ORIGINAL` to the frozen F I project and `CANDIDATE` to the F I project on this PR.

```bash
set -euo pipefail
out=$(mktemp -d)
mapfile -t roots < "$RECEIPTS/export-roots.txt"
(cd "$ORIGINAL" && lake build +Challenge && lake env leanexport Challenge -- "${roots[@]}" > "$out/challenge.ndjson")
(cd "$CANDIDATE" && lake build +Main && lake env leanexport Main -- "${roots[@]}" > "$out/solution.ndjson")
printf '%s  %s\n' cb924bb6b5ac40e0d3ff9ebd11dab9d2ad4f0edc86964e198fbe19b7d8921367 "$out/challenge.ndjson" \
  2071a2cafde9a399500df642e6d7e3e431fc26f14223122c25c39b206ec1b84f "$out/solution.ndjson" | sha256sum -c -
lean --run "$RECEIPTS/../CompareFocused.lean" "$out/challenge.ndjson" "$out/solution.ndjson" F4Sp3Sp1InstantonComplex.main_theorem
(cd "$CANDIDATE" && lake comparator --challenge-from-export "$out/challenge.ndjson" --solution-from-export "$out/solution.ndjson" --paranoid)
```
