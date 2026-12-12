# Lean proof evidence at 0cd09ee

The [inventory](0cd09ee.json) covers the 27 directories containing a tracked `comparator.json` at release commit [0cd09ee](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32). Their configs name 56 targets, counting declarations separately in each workspace. Each entry identifies the workspace tree, the SHA-256 of its two root Lean files and four build/configuration files, the allowed axioms, the pinned Lean toolchain and the resolved Git dependency set. The Git tree ID identifies all packaged imports, including files that the solution may never import. The five versioned registry URLs are the associations printed in the release README.

## Reproduce the inventory

Run the verifier from a Git checkout containing this commit.

```sh
python3 proof_evidence/verify_inventory.py
```

This reads Git objects and compares the complete generated JSON with the checked-in inventory. It requires Python 3.8 or later and Git. It uses no network. To compare the actual bytes of the tracked workspace and evidence files against the release too, add `--check-checkout` in a checkout of the release. Additional files or workspaces have no effect on either check. Use `--write --inventory /path/to/copy.json` to generate a separate copy. None of these commands runs a proof checker.

## Historical evidence

| Evidence attached to a run | Count | What the entry records |
| --- | ---: | --- |
| Raw transcript | 19 | File path and SHA-256, printed Challenge and Main export lists containing the configured targets, individual checker invocations, and presence of the comparator's final success message |
| Manifest only | 29 | 21 exceptional run summaries without a log and eight Clifford run records across six workspaces. Shared Clifford verification IDs are counted once within their workspace. |
| README only | 9 | The cited line, comparison mode, reported checkers, and explicit exit code where supplied |

Fifteen workspaces have at least one raw transcript. Of the 19 logs, 12 print the final success message. The other seven comprise five runs with a manifest-reported exit of 1 and two runs with an unknown exit. The E I and E IX paranoid logs end during a checker invocation and their manifest leaves the process exit unknown. E VIII's paranoid log also ends during a checker invocation, and its manifest records exit 1. The F I **plain** transcript ends in success with reported exit 0. E VIII's **plain** transcript records a nanoda stack overflow and default Lean acceptance, with reported exit 1. Its manifest says that an imported source file changed after that run and before packaging.

`checker_invocations` records one result per printed start, in order within each checker. An absent checker has no observed start. An invocation can end with an acceptance, a rejection, or no printed verdict. A resource exhaustion can generate a rejection marker. A transcript that prints six accepted checker names supplies six configurations, including Lean's default and paranoid builds. `reported_exit` comes from the named release README or manifest and is null when undocumented. A success message, an individual checker's exit and the comparator process exit are distinct observations.

The SHA-256 values computed here identify the release files. A match to a historical README or manifest identifies the particular bytes covered by that digest. In particular, matching just `Challenge.lean` and `src/Main.lean` cannot establish the runtime contents of imported modules. The printed export lines identify declaration names. Historical checker executable and binary proof-export digests are unavailable in these records. The reported toolchain and dependency revisions describe the published workspace. The historical logs do not independently identify the entire environment used to produce them.

## Shared F4 evidence

The standalone F4 project has a matching theorem in the exceptional E IV archive. All 140 files in [E IV](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-instanton-elliptic-complex) are byte-identical at the corresponding paths in the [standalone workspace](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/f4_instanton_elliptic_complex/lean), including both roots, the comparator configuration and the dependency lock. The two local import closures from Challenge and Main contain the same 135 Lean files. The [E IV paranoid transcript](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-IV-paranoid.log) names `F4InstantonComplex.main_theorem` and records acceptance by all six checker configurations. Its SHA-256 is `bf3d3d79ebac61fe048c11bc2e930ecf454204463c507d8cea5bc7d7b1b192ad`, and the [E IV run entry](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/verification.json) records exit 0. This archived run supports the shared target and proof closure. The standalone project adds six modules outside that closure and has its own README verification claims. The inventory counts the E IV transcript once.

From the repository root, `python3 proof_evidence/check_f4_overlap.py` reproduces the file and import comparison using the frozen Git objects.

## Later replays

The six original Clifford workspaces have fresh Linux runs with input and executable hashes, full transcripts and process exit codes in [PR #104](https://github.com/NousResearch/math-and-science/pull/104). Two supplemental projects supply the five remaining concrete Clifford endpoints. All six checkers accepted the three upper bounds and the two lower bounds. [Supplemental endpoints and transcripts](https://github.com/NousResearch/math-and-science/pull/100)

Five more frozen workspaces have fresh six-checker transcripts covering rendezvous, spectral Wegner, four-dimensional MSRD, deterministic factoring under Dirichlet GRH and spectral Turán. The same index records the individual outcomes or stopping points of the exceptional comparisons. These later runs are outside the historical counts above. [Fresh replays and diagnostics](https://github.com/NousResearch/math-and-science/pull/107)

[PR #4](https://github.com/NousResearch/math-and-science/pull/4) provides a complementary release receipt verifier. The [exceptional archive recipe](../exceptional_instanton_symbols/README.md#reproduce-the-archived-proof-material) gives a reproducible digest for the frozen sources and historical logs. CI work remains open in [issue #21](https://github.com/NousResearch/math-and-science/issues/21).
