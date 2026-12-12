# F I imports for the main theorem

The `LowestWeight` proofs use `CF`, `cwedge`, `cRank`, `wt` and `Graded`, which are available from `Lemmas.SplitDefs`. The original first line imported `Lemmas.SplitFull` and brought in the entire absolute quartic-rank calculation. The theorem `symbol_bounds` takes its quartic arrow bound from `quartic_relative_rank`. [Definitions](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/SplitDefs.lean#L16-L31) · [Use in the main proof](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/SymbolBounds.lean#L4-L8)

| Local project measure | Frozen Main | One-import change |
|---|---:|---:|
| Reachable modules, including Main | 241 | 153 |
| Source lines in the reachable modules | 4,605 | 3,609 |
| Packaged modules | 249 | 249 |

Use `lake build +Main` to build the configured solution module. Use `lake build +Lemmas.SplitFull` to request the optional absolute certificate directly. The unqualified `lake build` still selects the complete Lemmas library. Consumers of the optional declarations can import `Lemmas.SplitFull` explicitly. [Lake target configuration](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/lakefile.toml#L1-L23)

The candidate has one changed import in the frozen project. It retains the original Part1 proof and the original private `RelQ.val_enrich` proof. PR #122 changes the optional Part1 certificate itself. PR #3 changes the private relative-quartic proof still used by the main theorem. [Part1 repair](https://github.com/NousResearch/math-and-science/pull/122) · [Private proof change](https://github.com/NousResearch/math-and-science/pull/3)

## Verification

The 153-module build reused 147 frozen prerequisite objects. Lean rebuilt LowestWeight, SplitRankOne, SplitRankTwo, SymbolBounds, Forward and Main. The default and paranoid module checkers each replayed those six compiled modules. Five of their compiled files, including Main, matched the Part1-repaired project byte for byte. The import header changed the compiled LowestWeight module.

The complete export contains 10,298,404 NDJSON records and 550,480,114 bytes. Comparing it against the Part1-repaired full export found **one changed byte** at zero-based offset 493,840,660. The name of the generated helper `cRank_weight_orbit_le._proof_1_2` ends in `_3` in this export. It has no name collision or descendants. The declaration graph is identical under this one rename. The checker verdicts recorded on the earlier export retain their original input digest. [Name-table and proof comparison](verified-rename.json) · [Earlier full export](https://github.com/NousResearch/math-and-science/tree/8a52e7f2e1ded39faf4e9f3006f182238bab7b11/proof_evidence/f-i-part1-memory/full-main)

| Full export | SHA-256 |
|---|---|
| Part1 repair | `2071a2cafde9a399500df642e6d7e3e431fc26f14223122c25c39b206ec1b84f` |
| One-import change | `6450a591355ccf2dade1bf11c3093652050d2b6b45183ac1754244705c789b3b` |

An initial Linux comparison of the full theorem type stopped when the guest had less than 4 GiB of available memory. Both native module replays and the full export comparison had finished. The [Linux run receipt](export-only.json) records the exact inputs, module checks and memory limits. The independent macOS Lean 4.35.0 comparison then matched the exact fresh full Main to the original Challenge and checked its permitted axioms in 202.975 seconds, with exit 0. [Exact type and axiom receipt](native-type-check/README.md)

The targeted build shared the host with an active comparator. Reuse and resource telemetry in the receipts describe this run. The module counts provide the comparison of build scope.

## Combining the proposed changes

PR #3, PR #122 and this change edit different Lean files. Their source-line counters in the F I verification JSON have to describe the combined sources. The 249 packaged modules include optional proofs. The source-workspace total below applies the exact line deltas to the repository’s historical count of 5,558. The other two columns come directly from walking each proposed Main import graph. [All eight combinations and pinned inputs](source-combinations.json)

| Sources | Main modules | Reachable lines | Source-workspace lines |
|---|---:|---:|---:|
| This PR | 153 | 3,609 | 5,558 |
| This PR and #3 | 153 | 3,624 | 5,573 |
| This PR and #122 | 153 | 3,609 | 5,677 |
| All three | 153 | 3,624 | 5,692 |

## Reproduction

The project is `exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex`. Use the pinned Lean 4.35.0 release and its declared project dependencies. With `PROJECT` and `RECEIPTS` set to the absolute paths of the project and this evidence directory, reproduce the local import inventory and build with Bash.

```bash
set -euo pipefail
python3 "$RECEIPTS/check-closure.py" "$PROJECT"
cd "$PROJECT"
lake build +Main
mods=(Lemmas.LowestWeight Lemmas.SplitRankOne Lemmas.SplitRankTwo Lemmas.SymbolBounds Lemmas.Forward Main)
lake env leanchecker --verbose "${mods[@]}"
lake env leanchecker-paranoid --verbose "${mods[@]}"
```

Export and check the candidate, then compare with the earlier project’s full export using the streaming verifier. Set `PART1_EXPORT` to the absolute path of that earlier uncompressed NDJSON file.

```bash
mapfile -t roots < "$RECEIPTS/export-roots.txt"
out=$(mktemp -d)
lake env leanexport Main -- "${roots[@]}" > "$out/main.ndjson"
sha256sum "$out/main.ndjson"
mkdir "$out/part1-main"
ln -s "$PART1_EXPORT" "$out/part1-main/solution.ndjson"
tar -chf - -C "$out" part1-main/solution.ndjson | zstd -q -o "$out/part1.tar.zst"
zstd -q "$out/main.ndjson" -o "$out/main.ndjson.zst"
python3 "$RECEIPTS/verify_export_rename.py" "$out/part1.tar.zst" "$out/main.ndjson.zst"
```
