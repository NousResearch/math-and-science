# Exact length of the fixed GF(4) phase-polynomial decomposition

`PdcParametricGF.gf2p2_exact_optimum` proves that every list of natural-number columns with the frozen six-variable signature has length at least 17. The original target itself supplies a list of length 17 with that signature. The result applies to this fixed ancilla-free phase-polynomial model modulo diagonal Clifford phases. The enumeration of 1,008 minimizers is a separate result of the Python checker.

The proof takes the parity of multiplicities at each of the 63 nonzero six-bit columns. Truncating higher bits and cancelling repeated columns preserves every tensor coordinate. The length of the resulting list is at most the original length. Boolean-lattice inversion reconstructs each support value from its moments. Fixing the 41 moments of degrees one through three leaves 22 generators, the indicators of nonzero subsets of masks of degree four or higher. The target weight is 1 modulo four. Each generator has weight 3 modulo four and any two have odd intersection. The induction also tracks the parity of each intersection with the current support. It follows that the reduced length is 1 or 2 modulo four. Applying the released lower bound of 16 to the reduced list gives 17. [Released lower bound](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/primal_dual_clifford_t/lean/pdc-dual-parametric-gf2k/src/Lemmas/ConcreteGF.lean#L29-L40)

## Reproduce

Run the following from this directory inside a checkout containing commit `0cd09ee741e400dbb8fa2f08b53485259d3eca32`. Choose a fresh output directory. The preparation script reads the four definitions in the theorem from both frozen Git objects and checks that their declarations match. The composed workspace imports the frozen proof of the 16-column floor, its dependencies and their original Lake pins. [Signature and target](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/primal_dual_clifford_t/lean/pdc-dual-parametric-gf2k/src/Lemmas/Defs.lean#L5-L36)

```sh
python3 prepare.py --repo "$(git rev-parse --show-toplevel)" --mode composed /tmp/gf4-composed
cd /tmp/gf4-composed
lake exe cache get
lake build +Main Challenge
lake comparator --paranoid
```

The alternative `--mode deduction` generates a dependency-free workspace for `PdcParametricGF.GF4Certificate.optimal_of_lower`. Its statement takes the 16-column floor explicitly as an argument. Run `lake build +Main Challenge` and `lake comparator --paranoid` in that workspace. Both modes compile the same `Optimality.lean`.


## Independent comparator replay

The [unconditional target](receipts/composed.json) passed all six distinct stock `lake comparator --paranoid` configurations in 248.3 seconds, including both endpoints in one theorem. The [standalone deduction](receipts/deduction.json) passed in 117.9 seconds. Each receipt includes its raw log digest, the generated source digests and the Linux checker identities. The accompanying `*-exports.json` files identify a separate sandboxed re-export of the selected declarations after acceptance.
