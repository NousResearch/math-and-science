# Signature-length lower bounds for the frozen GF(2⁹) and GF(2¹⁰) targets

These two Lean files instantiate `PdcParametricGF.gf2k_universal_seven_k_lower_bound` for the frozen primal target lists. They prove a lower bound on the length of every parity-column list with the same full signature as the given target. [Primal challenge at commit 0cd09ee](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/primal_dual_clifford_t/lean/pdc-primal-gf-extensions/Challenge.lean)

| File and theorem | Target columns | Nonzero masks checked | Lower bound |
| --- | ---: | ---: | ---: |
| `PackedChunk9.lean`, `Degree9Lower.frozen_lower` | 161 | 511 | 63 |
| `PackedChunk10.lean`, `Degree10Lower.frozen_lower` | 196 | 1,023 | 70 |

Each file imports the parametric project's `Main` and reproduces its own primal target declaration byte for byte. The two upstream projects use the same module names. To check the copied declarations, run the following from `pdc-dual-parametric-gf2k` with the two frozen projects next to each other.

```sh
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
import re

source = Path("../pdc-primal-gf-extensions/Challenge.lean").read_bytes()
for k in (9, 10):
    pattern = rb"def gf2p%d_target : List Nat := \[.*?\]" % k
    expected = re.search(pattern, source, re.S).group()
    certificate = Path(f"supplemental/PackedChunk{k}.lean").read_bytes()
    assert re.findall(pattern, certificate, re.S) == [expected]
    print(k, sha256(expected).hexdigest())
PY
```

The SHA-256 digests are `e77fe866da61fdb2e6cc128c3eac1d240ba72db451a11505d773d8310e93e5b7` for degree 9 and `4bbad96cf7c4e3ea8fe75a7963464ca102058dc6b83c2f799e8b262fe3c32c1c` for degree 10.

Run the proofs with the project's pinned Lean toolchain and dependencies.

```sh
lake build +Main:olean
lake env lean -j1 -M4200 -s 32768 supplemental/PackedChunk9.lean
lake env lean -j1 -M4200 -s 32768 supplemental/PackedChunk10.lean
```

Require exit status zero for each command. Each final `#print axioms` should report exactly `propext`, `Classical.choice` and `Quot.sound`. These supplement the separately configured comparator targets. The commands above check the additional corollaries with the pinned Lean kernel.

The proofs first evaluate the original `checkTripartite` and `sliceTable` on the frozen target. For each nonzero mask `a`, bit `r * k + c` of `bits a` supplies entry `(r,c)` of a proposed left inverse over GF(2). The original `checkInvWitness` checks the inverse product against the identity matrix. The proof breaks its mask range into groups of at most four for `decide +kernel` and proves that their concatenation is the entire range. Finally, `nodiv_bool_of_invWitness` supplies the no-zero-divisors premise for the universal theorem.

## Linux comparator replay

The Linux arm64 comparator exported both unconditional lower-bound corollaries from its independent Challenge and Solution. Its process exited 0 after 4615.3 seconds. The transcript records 6 distinct checker acceptances (nanoda, Lean paranoid, lean4lean, con-leche, con-ron, Lean default). [Transcript](comparator/comparator-paranoid.log) · [Run information](comparator/replay.json)

From this supplemental directory, choose a new destination and run the following commands with the pinned Linux toolchain, Mathlib cache and bubblewrap available. The preparation script verifies the SHA-256 of all 15 source and configuration inputs before writing the workspace. The original release workspaces retain their separate comparator configurations.

```sh
python3 comparator/prepare.py /tmp/pdc-lower-replay
cd /tmp/pdc-lower-replay
lake exe cache get
lake comparator --paranoid
```
