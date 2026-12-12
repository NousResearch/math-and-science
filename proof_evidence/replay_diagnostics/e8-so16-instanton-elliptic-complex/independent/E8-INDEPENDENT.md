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
