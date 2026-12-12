# Source-bound F I quartic Part1 proof

The repaired Lean proof checks all 1,008 original finite tests at indices 2016 through 3023. It gives 21 nonzero rows in the densest 42-entry block their own private proofs, assembles that block by cases, proves the other 23 blocks separately, then assembles the original theorem. The public name, type, source test and its data are preserved. All other 253 pinned project files matched the original in both workspaces. [Original theorem](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean#L1-L6) · [Finite test and replay theorem](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyReplay.lean#L16-L40)

| Scope | Fresh result |
|---|---|
| Original module with its original proof | The module build ended after 3,695.41 seconds at a sustained paging limit. Over the final 45-minute observation, resident plus swapped memory ranged from 27,381,552 to 27,442,820 KiB, user CPU occupied 8.68% of one core and full guest I/O stalls occupied 48.02% of wall time. Lake reported compiler exit 143 after a controlled SIGTERM. |
| Same module with the repaired proof | Standard `lake build +Lemmas.FourSyzygyPart1` succeeded in 70.655 seconds from its 17 original compiled project prerequisites. Peak charged service memory was 2,830,299,136 bytes, with zero charged swap and 71.395 CPU seconds. |
| Type and allowed axioms | The release Lake comparator routines matched the repaired target to the exact original signature and checked the solution's dependency closure against Classical.choice, Quot.sound and propext, exit 0 in 13.473 seconds. |
| Linux independent kernel | Bundled release lean4lean accepted all 3,458 declarations of the repaired dependency export in 82.341 seconds. |
| macOS independent kernels | Verified con-ron and con-leche each accepted 3,461 declarations from the identical export, in 48.025 and 99.508 seconds respectively. Both exited 0. The kernel implementations report their own declaration counts. [Commands and raw output](macos-arm64/README.md) |

The reference export uses the original signature and replaces only its old proof body with `sorry`. Only the reference has this substitution. The independently checked candidate export includes the repaired proof and passed the allowed-axiom gate. The original full Main target has additional obligations. [F I Main](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Main.lean)

`result.json` records the source and binary SHA-256 digests, every copied prerequisite artifact, exit codes, resource accounting, commands, log hashes and both export digests. The uncompressed reference export was 24,300,647 bytes and the candidate export was 27,315,612 bytes. The six raw command outputs accompany the receipt. The empty export logs reflect that the binaries wrote the export on stdout, captured separately.

The macOS release Lean default and paranoid executables separately accepted the same exported proof in 67.240 s and 97.655 s. A single-worker macOS nanoda run reached a 5 GiB process-footprint guard after 29.042 s and returned no verdict. [Native checker transcripts and reproduction](macos-additional/README.md)

The full F I Main built with the one-file repair. Its complete theorem type and allowed axioms matched the frozen repository Challenge. [Full project build and export comparison](full-main/README.md)

## Focused release comparator

The Linux arm64 Lean 4.35.0 `lake comparator --paranoid` command exited 0 in 1,045.492 s. The release checked the complete Part1 proof and its export dependencies against the original Part1 signature. All six named configurations accepted. The release driver invoked nanoda twice. Its other invocations were Lean paranoid, lean4lean, verified con-leche, verified con-ron and Lean default. The type-only reference and the proved candidate are described above. The complete F I Main has separate results. [Raw release transcript](stock-paranoid.log) · [Input digests, timing and overlap](stock-paranoid.json)

After reproducing both exports below, run the complete comparison from the candidate project using the supplied single-theorem configuration.

```bash
(cd "$CANDIDATE" && lake comparator --config "$RECEIPTS/single-theorem.json" --challenge-from-export "$out/reference.ndjson" --solution-from-export "$out/candidate.ndjson" --paranoid)
```

## Reproduction

Use Bash and the Linux AArch64 Lean 4.35.0 release recorded in the receipt. Prepare two disposable copies of the frozen F I project with its pinned dependencies at `REFERENCE` and `CANDIDATE`. Set `RECEIPTS`, `REFERENCE`, `CANDIDATE` and `TOOLCHAIN` to absolute paths. The root of the project is `exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex`. The build reused the 17 original local prerequisite modules ending at `Lemmas.FourSyzygyReplay`. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.35.0)

```bash
set -euo pipefail
export PATH="$TOOLCHAIN/bin:$PATH" LEAN_NUM_THREADS=1
out=$(mktemp -d)
mapfile -t roots < "$RECEIPTS/export-roots.txt"
cp "$RECEIPTS/Reference.lean.txt" "$REFERENCE/src/Lemmas/FourSyzygyPart1.lean"
cp "$RECEIPTS/../../exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean" "$CANDIDATE/src/Lemmas/FourSyzygyPart1.lean"
for flavor in reference candidate; do
  dir="$REFERENCE"
  if [[ "$flavor" == candidate ]]; then dir="$CANDIDATE"; fi
  (cd "$dir" && lake build +Lemmas.FourSyzygyPart1)
  (cd "$dir" && lake env leanexport Lemmas.FourSyzygyPart1 -- "${roots[@]}") > "$out/$flavor.ndjson"
done
printf '%s  %s\n' 3ee076521569ab38e9d37aefa1cc396977622d342f29245825be430ffae56cbe "$out/reference.ndjson" \
  7331cff1cbc04eeb7f1c70fd9deace33058bd860a6c4b2e41cfad9028573ab42 "$out/candidate.ndjson" | sha256sum -c -
lean --run "$RECEIPTS/CompareFocused.lean" "$out/reference.ndjson" "$out/candidate.ndjson" F4Sp3Sp1InstantonComplex.FourSyz.part1
lean4lean --import "$out/candidate.ndjson"
```

The [independent triangular-table replay](https://github.com/NousResearch/math-and-science/tree/be6de10bd11c76bcc8803b0a337a82da16f6750c/proof_evidence/f-i-quartic-coverage/triangular) checks every signed relation against the frozen source and identifies the nonzero cases in this block.
