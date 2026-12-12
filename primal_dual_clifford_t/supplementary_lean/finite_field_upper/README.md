# Lean certificates for the 17-, 29- and 77-column upper bounds

This workspace proves a concrete upper bound for each of the three frozen targets from the [parametric lower-bound challenge](../../lean/pdc-dual-parametric-gf2k/Challenge.lean). The 17-column and 29-column target lists witness their own signatures. For the 18-variable degree-6 target, the proof checks the 77-column AlphaTensor-Quantum solution against the frozen 150-column parity list. It uses the [same signature predicate](Challenge.lean) as the 169-column upper-bound challenge. The witness certifies the fixed-signature model.

| Target | Named declaration in the PdcPrimalGFExt namespace | Upper bound |
|---|---|---:|
| GF(2²), comp2 | `gf2p2_primal_upper_bound` | 17 |
| GF(2³), comp2 | `gf2p3_primal_upper_bound` | 29 |
| GF(2⁶), comp1 | `gf2p6_primal_upper_bound` | 77 |

The degree-6 witness is from the `gf_2pow6_mult_comp1` solution in the [bundled ATQ archive](../../benchmarks/atq/multiplication_finite_fields_no_gadgets.npz). Its 77 Boolean rows are read as little-endian parity masks. The [solution](src/Main.lean) applies the packed-signature comparison from the repository's original primal proof. [Original AlphaTensor-Quantum data](https://github.com/google-deepmind/alphatensor_quantum/blob/3def81a2a42666416a4a8041eea6e1bc98bc8e9f/decompositions/multiplication_finite_fields_no_gadgets.npz)

The Linux arm64 comparator exported all three target names from Challenge and Main, and all six distinct checker configurations accepted them. This independent replay used Lean 4.35.0, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and bubblewrap. The default and optional checkers produced a final exit code of zero. The replay metadata binds the nine input files and the raw transcript by SHA-256. These new declarations supplement the six original Clifford workspaces. [Transcript](comparator-paranoid.log) · [Replay manifest](replay.json)

Run from this directory on Linux with the pinned toolchain and bubblewrap.

```sh
lake exe cache get
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid
```
