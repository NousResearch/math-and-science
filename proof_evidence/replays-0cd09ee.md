# Additional Lean comparator replays

These records cover fresh invocations on the frozen release at [0cd09ee](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32). Each record identifies the modules and named targets, input digests, dependency pins, Lean version, command, output hash and observed checker verdicts. The compiler used the pinned Mathlib cache and ordinary-user bubblewrap on Linux arm64. In strict mode, a successful run reports six distinct checkers.

| Workspace | Mode | Observed result | Record and transcript |
|---|---|---|---|
| `msrd_full_blocks_dim4_m2/lean` | paranoid | 6 checkers accepted (exit 0) | [Record](../msrd_full_blocks_dim4_m2/receipts/replays-0cd09ee/comparator-paranoid.json) · [Log](../msrd_full_blocks_dim4_m2/receipts/replays-0cd09ee/comparator-paranoid.log) |
| `rendezvous_k_sets/lean` | paranoid | 6 checkers accepted (exit 0) | [Record](../rendezvous_k_sets/receipts/replays-0cd09ee/comparator-paranoid.json) · [Log](../rendezvous_k_sets/receipts/replays-0cd09ee/comparator-paranoid.log) |
| `spectral_wegner_3_over_sqrt2/lean` | paranoid | 6 checkers accepted (exit 0) | [Record](../spectral_wegner_3_over_sqrt2/receipts/replays-0cd09ee/comparator-paranoid.json) · [Log](../spectral_wegner_3_over_sqrt2/receipts/replays-0cd09ee/comparator-paranoid.log) |
| `exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex` | plain | Incomplete at Building Main | [Record](replay_diagnostics/e8-so16-instanton-elliptic-complex/comparator-plain.json) · [Log](replay_diagnostics/e8-so16-instanton-elliptic-complex/comparator-plain.log) |
| `exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex` | plain | Incomplete at Building Main | [Record](replay_diagnostics/f4-sp3-sp1-instanton-elliptic-complex/comparator-plain-trial.json) · [Log](replay_diagnostics/f4-sp3-sp1-instanton-elliptic-complex/comparator-plain-trial.log) |
| `spectral_turan_icosahedron/lean` | paranoid | Incomplete at Building Main | [Record](replay_diagnostics/spectral_turan_icosahedron/comparator-paranoid.json) · [Log](replay_diagnostics/spectral_turan_icosahedron/comparator-paranoid.log) |

A Challenge can export before its proposed solution builds. Interrupted builds provide no acceptance verdict on that solution. The diagnostics record the stopping condition. Frozen E VIII has independently matching Linux and macOS Challenge exports (148,628,752 bytes, SHA-256 `e1b478bcf1f0d7c908ec205965e9e742e0024d83118425a5f9ac7590e0eba32e`). Compilation and arithmetic on the modified E VIII model are reported separately in [PR #106](https://github.com/NousResearch/math-and-science/pull/106). The six original Clifford runs and the historical 27-workspace inventory have separate records. [Clifford replays](https://github.com/NousResearch/math-and-science/pull/104) · [Historical evidence](https://github.com/NousResearch/math-and-science/pull/105)

The [F I comparison](f-i-pr3-declaration/README.md) isolates the checker-sensitive declaration changed in PR #3. It includes the original and proposed source bindings and shows the three reproduced original checker failures.
