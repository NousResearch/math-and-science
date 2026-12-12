# Independent verified-mode checks of the repaired F I Part 1 proof

Both release checkers accepted all 3,461 declarations in the same focused export of `F4Sp3Sp1InstantonComplex.FourSyz.part1`. The proof covers the 1,008 triangular-table cases at indices 2,016 through 3,023. The checkers ran sequentially on macOS 27.2.1 arm64 using Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with `--verified --jobs=1 --progress=1000`. These receipts cover the repaired declaration and the other roots in this export. A full-project comparator exercises additional declarations and checkers. [Original Part 1 statement](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean#L3-L5)

| Attempt | Process result | Elapsed | Maximum RSS |
|---|---|---:|---:|
| con-ron, 1.5 GiB guard | Supervisor sent SIGKILL after the RSS crossed the guard. No checker verdict. | 16.875 s | 1,624,031,232 bytes |
| con-ron, 5 GiB guard | Exit 0, accepted 3,461 declarations | 48.025 s | 2,053,029,888 bytes |
| con-leche, 5 GiB guard | Exit 0, accepted 3,461 declarations | 99.508 s | 1,722,990,592 bytes |

The 5 GiB runs had six minutes each. The supervisors sampled resident size and physical footprint every 50 ms. Maximum RSS in the table is the final OS resource-usage measurement. Each attempt directory includes the exact supervisor, terminal JSON, and verbatim stdout and stderr. Filenames identify the checker. In each JSON the input and binary SHA-256 digests bind the run, and the output digests bind its transcript.

The candidate `FourSyzygyPart1.lean` SHA-256 is `963178a2e087490aeedc5255f0affbe48a2977f520c23c9bbe67acc6819684fb`. Its intact-project compiled module SHA-256 is `ec1c78b12396a33eb172af33b25a211bb587fa3694e70c68adfb52824fbc9542`. The NDJSON has 27,315,612 bytes and SHA-256 `7331cff1cbc04eeb7f1c70fd9deace33058bd860a6c4b2e41cfad9028573ab42`.

## Reproduce

With the candidate project built under the pinned toolchain, run the export in its project directory using the exact root order in `roots.txt`. Set `RECEIPTS` to this evidence directory and `RUN` to an empty absolute directory for the outputs.

```sh
xargs lake env leanexport Lemmas.FourSyzygyPart1 -- < "$RECEIPTS/roots.txt" > "$RUN/candidate.ndjson"
cd "$RUN"
shasum -a 256 candidate.ndjson
python3 "$RECEIPTS/5GiB/guard.py" con-ron
python3 "$RECEIPTS/5GiB/guard.py" con-leche
```

The supervisor checks the exact candidate and release binary hashes before launching a checker. To rerun the historical 1.5 GiB configuration, use its own supervisor in a separate output directory.
