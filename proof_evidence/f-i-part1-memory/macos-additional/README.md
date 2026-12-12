# Lean default, Lean paranoid and nanoda on the repaired F I Part 1 export

The macOS arm64 Lean 4.35.0 default and paranoid checkers both accepted the focused export of `F4Sp3Sp1InstantonComplex.FourSyz.part1`. The serial nanoda run reached its 5 GiB physical-footprint guard and yielded no verdict. The same 27,315,612-byte input was used for each run, SHA-256 `7331cff1cbc04eeb7f1c70fd9deace33058bd860a6c4b2e41cfad9028573ab42`. This export covers the 1,008 cases of the repaired Part 1 certificate and its exported dependencies. Each invocation ran independently on macOS 27.2.1. [Frozen theorem statement](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/FourSyzygyPart1.lean#L3-L5)

| Release checker | Process result | Elapsed | Maximum RSS |
|---|---|---:|---:|
| `leanchecker` | Exit 0 | 67.240 s | 1,729,183,744 bytes |
| `leanchecker-paranoid` | Exit 0 | 97.655 s | 2,064,580,608 bytes |
| `nanoda_bin` | Supervisor sent SIGKILL at a sampled physical footprint of 5,380,019,000 bytes | 29.042 s | 4,390,223,872 bytes |

Both Lean checkers used the stock `--silent --from-export` arguments. In this mode the checker parses the NDJSON into an empty kernel environment, replays the declarations and checks the quotient constants. Success returns 0 with no output. The Linux-built export requires no local project `.olean` dependencies for this mode. [Release kernel driver](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lean/LeanChecker.lean#L60-L90)

The nanoda configuration includes the stock three permitted axioms and both Nat and String extensions. Its file path is local to the replay directory and its thread count is one, reduced from Lake's four. The frozen F I project enables nanoda, which also appears in the paranoid bundle. Both registrations use the same executable and Lake configuration. This receipt records one serial invocation. All three processes ran sequentially with a six-minute limit, `LEAN_ABORT_ON_PANIC=1` and `LEAN_NUM_THREADS=1`. The 5 GiB guard sampled both RSS and physical footprint every 50 ms. [Lake configuration and dispatch](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lean/lake/Lake/CLI/Check.lean#L407-L437) · [Release checker flags](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lean/lake/Lake/CLI/Check.lean#L569-L581)

## Reproduce

Place the exact export in an empty directory under the name `candidate.ndjson`. Set `RECEIPTS` to this evidence directory. The runner checks the candidate and binary SHA-256 digests before launch and saves each process's verbatim output and terminal receipt in the working directory.

```sh
python3 "$RECEIPTS/guard.py" nanoda_bin
python3 "$RECEIPTS/guard.py" leanchecker
python3 "$RECEIPTS/guard.py" leanchecker-paranoid
```
