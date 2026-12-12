# Additional kernel checks of the E VIII export

The theorem is `E8So16InstantonComplex.main_theorem`. The original comparator built the frozen workspace, compared the theorem's type with Challenge and checked the permitted axioms. It retained the exact Challenge (148,628,752 bytes) and solution (553,002,053 bytes) exports. The runs here operate on that solution after verifying the SHA-256 of both inputs. Their scope is one checker at a time. The original combined comparator transcript has SHA-256 `f82cff62ffce1370d1712a71230b4d166a4367bf393ebedfa3acb514947bb2d1`. [Frozen workspace](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex) · [Comparator replay](https://github.com/NousResearch/math-and-science/pull/107)

## Single-threaded nanoda

The Linux AArch64 release binary ran for 4,768.87 seconds with one checker thread and a 256 MiB main-thread stack. Peak sampled RSS plus swapped memory for that process was 25,043,008 KiB (23.88 GiB). A ten-second monitor sent SIGTERM after three consecutive samples showed less than 384 MiB available RAM and less than 1 GiB free swap. The sandbox returned 143. Both checker output streams were empty. The result leaves nanoda's verdict open.

`nanoda.json` contains the exact command and thresholds, UTC timestamps, input and executable digests, and original-to-serial configuration changes. `nanoda-samples.jsonl` contains the complete observations and has the SHA-256 recorded in the receipt. The VM had approximately 14.6 GiB RAM, 8 GiB zstd zram and 6 GiB disk swap. Two smaller cgroup-limited GF(4) checks shared this VM early in the run. The guard measured the whole guest. Process memory and CPU figures are specific to nanoda. The changed configuration field was `num_threads`, from four to one. In this version one thread selects the sequential loop on the main thread. [Serial loop, parallel dispatch and selection](https://github.com/ammkrn/nanoda_lib/blob/3a2407216ee84a75f9e1aead6803d0578be06ae7/src/tc.rs#L141-L186)

## Verified-mode con-ron with a memory cgroup

The release binary parsed and installed all 66,751 file records, then reported 62,000 of 65,649 pending checks complete. The Linux kernel identified the checker as the process killed by its memory cgroup. The systemd service used 1,151.435 seconds of CPU in 1,161.854 seconds of wall time, with 12,058,624,000 bytes peak cgroup memory and 4,294,967,296 bytes peak swap. The 11,500 MiB memory and 4,096 MiB swap limits applied to this run. The last progress record names a completed declaration. A stride of 1,000 leaves the declaration being checked at interruption unknown. The checker issued no verdict.

`conron.json` records the limits, source and binary pins, reconstructed invocation, resource accounting and Linux OOM diagnostic. `conron.log` contains the complete 11,142-byte checker transcript. [Progress and check accounting](https://github.com/leanprover/con-ron/blob/dd8d8218892c871276b1e569d3decbb368bba1b6/crates/con-ron/src/driver.rs#L480-L515)

## Reproduction

Use the release and binary SHA-256 values in `release.json`. The Linux AArch64 release contains both independent executables. The release-stage CMake records their source pins. [Lean 4.35.0 release](https://github.com/leanprover/lean4/releases/tag/v4.35.0) · [Release build pins](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/CMakeLists.txt#L1062-L1102)

With the pinned dependencies and release available, use Bash from the frozen workspace above. Set `RECEIPTS` to this directory, `TOOLCHAIN` to the unpacked toolchain and `EXPORTS` to a writable export directory, all as absolute paths.

```bash
set -euo pipefail
export PATH="$TOOLCHAIN/bin:$PATH"
lake build +Challenge +Main
mapfile -t roots < "$RECEIPTS/export-roots.txt"
lake env leanexport Challenge -- "${roots[@]}" > "$EXPORTS/challenge.ndjson"
lake env leanexport Main -- "${roots[@]}" > "$EXPORTS/solution.ndjson"
args=(--toolchain "$TOOLCHAIN" --challenge "$EXPORTS/challenge.ndjson" --solution "$EXPORTS/solution.ndjson")
python3 "$RECEIPTS/recheck.py" --kernel nanoda "${args[@]}" --verify-only
python3 "$RECEIPTS/recheck.py" --kernel nanoda "${args[@]}"
```

The driver uses Python 3.11+, Linux process accounting and the recorded bubblewrap binary. Its checker sandbox uses the recorded input and configuration paths, with the toolchain mounted under `/tmp/toolchain` for portability. The control option checks both exports and the two applicable executable digests before launch. Resource stops depend on the available machine.

For the first con-ron run, execute the following command from the same Bash session on Linux with a systemd user manager and delegated memory controller. The original test used an equivalent transient system service with an unprivileged account.

```bash
systemd-run --user --wait --pipe -p MemoryMax=11500M -p MemorySwapMax=4096M -p CPUQuota=100% \
  python3 "$RECEIPTS/recheck.py" --kernel con-ron "${args[@]}"
```

## Full solution export with the release Lean paranoid checker

The separate fresh replay of the original solution used the same release checker executable and `--silent --from-export` invocation selected by Lake. It returned 143 after a controlled SIGTERM at 7,240.509 seconds, without an acceptance or rejection. The original stock transaction supplies the prior challenge-type and allowed-axiom checks. Lean default and Lean paranoid use the Lean kernel with distinct release builds. The existing fresh default acceptance and the repository's historical paranoid transcript have their own scopes. [Checker entry point](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/LeanChecker.lean#L62-L92) · [Historical transcript](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-VIII-paranoid.log)

The full guest had approximately 14.6 GiB RAM and reached 19 GiB configured swap after two recorded disk-swap extensions. The checker spent 40 minutes and 1.775 seconds at 26.968426–26.968952 GiB resident plus swapped. Its service accrued 190.194 seconds of user CPU and 303.124 seconds of system CPU in that interval. Over a separate 802.555-second observation within the interval, guest full I/O stalls consumed 47.093% of wall time and the checker's threads incurred 7,802 major page faults per second. A controlled stop at this sustained paging limit preserved the input for a larger machine. At the stop, 64,716 KiB guest RAM and 3,384,656 KiB swap were available. The exact config, earlier short preparatory overlaps, resource limits, timestamps and binary hashes are recorded in `leanchecker-paranoid-full.json`.

The complete checker stdout/stderr is the zero-byte `leanchecker-paranoid-full.log`. The compressed `leanchecker-paranoid-samples.jsonl.gz` contains all 10-second samples and `leanchecker-paranoid-paging.jsonl` contains the separate paging measurements. The receipt binds both measurement streams to their SHA-256 digests. A reviewer can also repeat the stock binary command using the same `args` array as above. The reproduction driver checks the emergency free-memory threshold. The separate sustained-paging criterion was a local runtime decision and is recorded in the JSON.

```bash
python3 "$RECEIPTS/recheck.py" --kernel leanchecker-paranoid "${args[@]}" --verify-only
systemd-run --user --wait --pipe -p CPUQuota=100% \
  python3 "$RECEIPTS/recheck.py" --kernel leanchecker-paranoid "${args[@]}"
gzip -dc "$RECEIPTS/leanchecker-paranoid-samples.jsonl.gz" > "$EXPORTS/native-paranoid-samples.jsonl"
python3 "$RECEIPTS/replay-window.py" "$EXPORTS/native-paranoid-samples.jsonl" --minutes 40
```

## Verified-mode con-ron on the full guest

The independent checker naturally exited 2 after 1,134.847 seconds with `arena: expr constructor at capacity` on the private rank-269 proof `_private.Lemmas.QuarticSparseTwoSixtyNine.0.E8So16InstantonComplex.QuarticSparse.checked._proof_1_1`, fold position 64,008. The release calls this outcome *declined*. The first 62,922 of 65,649 queued checks succeeded. The 62,923rd step returned the capacity diagnostic and the final 2,726 remained unvisited. The single worker emits its heartbeat after storing the result, including when the result is an error. [Exit meanings](https://github.com/leanprover/con-ron/blob/dd8d8218892c871276b1e569d3decbb368bba1b6/crates/con-ron/src/driver.rs#L16-L24) · [Single-worker loop](https://github.com/leanprover/con-ron/blob/dd8d8218892c871276b1e569d3decbb368bba1b6/crates/con-ron/src/pool.rs#L170-L185)

This run had 15,330,060 KiB RAM and 19 GiB configured swap available to the guest, with one checker worker, a one-core CPU quota and a progress stride of one. The service peaked at 14,998,024,192 bytes memory and 4,850,290,688 bytes swap. No operating-system OOM, local guard or time limit ended the run. The release's packed arena handles have a fixed $2^{27}$-row bound per constructor, per tier. The diagnostic leaves the triggering constructor and tier unspecified. [Packed handle capacity](https://github.com/leanprover/con-ron/blob/dd8d8218892c871276b1e569d3decbb368bba1b6/crates/con-ron-core/src/arena/handle.rs#L72-L77) · [Capacity test](https://github.com/leanprover/con-ron/blob/dd8d8218892c871276b1e569d3decbb368bba1b6/crates/con-ron-core/src/arena/store.rs#L242-L260)

`con-ron-full.json` binds both original exports, the released binary, measurements and raw output. `con-ron-full-excerpt.log` gives the phase summaries and terminal diagnostic from the 10,506,399-byte raw transcript, SHA-256 `3826c7fb608b42304af4915be43147f80fec343591f3218f94eb1cc7cf8e75e0`. Reproduce the run from the export instructions above, then verify all printed declaration names and fold positions against the installation order.

```bash
set +e
systemd-run --user --wait --pipe -p CPUQuota=100% \
  python3 "$RECEIPTS/recheck.py" --kernel con-ron --full-guest "${args[@]}" > "$EXPORTS/con-ron-full.log" 2>&1
checker_exit=$?
set -e
printf 'checker exit %s\n' "$checker_exit"
python3 "$RECEIPTS/progress-order.py" "$EXPORTS/con-ron-full.log"
```

## The quartic pivot certificates

The unmodified release con-ron checker completed the internal `full217._proof_1_1` declaration 108.776 seconds after the preceding check in the single-worker retry. The supplied pivot list also has a direct arithmetic replay. The standard-library verifier reconstructs the 120 two-forms and physical axis order, selects the `(2,2,2,2,2,2,2,0)` quartic block and applies the source's ordered 217 pivots. All 224 columns reduce to zero. Each active pivot isolates one dimension by fraction-free elimination over the integers, proving rank 217 over the rationals and complexes. In a control, removing the final pivot leaves 32 nonzero coordinates across the residual columns. This finite check covers the indicated rank theorem. [Pivot list and theorem](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/QuarticSparseTwoSeventeen.lean#L3-L7) · [Finite replay and soundness theorem](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/SparseReplay.lean#L39-L48)

The second reconstruction uses the frozen 269 pivot keys in source order at weight `(2,2,2,2,1,1,1,1)`. It yields 280 columns with 5,904 signed entries and 1,712 distinct row coordinates. All 269 pivots are active and the residual is zero. Removing the final pivot leaves 84 nonzero entries. The source proves its Bloom-filtered scan agrees with the same integer elimination with empty columns discarded. Preserving empty placeholders gives the same first nonzero column at every pivot. [Rank-269 source](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/QuarticSparseTwoSixtyNine.lean#L3-L8) · [Scan and agreement proof](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas/QuarticSparseScan.lean#L19-L32)

Run `python3 quartic-pivots.py --repo /path/to/frozen/checkout --rank 217` and repeat with `--rank 269`. The verifier checks the SHA-256 digests of 16 Lean sources. The result files include signed matrix digests, pivot coefficients and negative controls.
