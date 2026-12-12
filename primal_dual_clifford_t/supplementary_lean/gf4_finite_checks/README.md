# Finite rank and moment checks for the six-variable GF(4) target

Four Lean declarations check the finite data used in the manuscript’s exact-count argument. The frozen target contains 17 distinct nonzero six-bit columns. The incidence matrix for the nonconstant square-free checks of degree at most three has rank 41. The punctured evaluations of all monomials of degree at most two have rank 22. The target's linear and quadratic moments vanish. [Checked declarations](src/Main.lean)

The modulo-four weight argument and its application to the lower bound appear in the [manuscript](../../paper.tex). Those deductions lie outside the four Lean declarations in this workspace.

The replay used only the standard library from the pinned Linux arm64 Lean 4.35.0 release. The stock comparator matched the four names in the Challenge and Main exports. All six distinct checkers accepted them and the command exited 0. [Full transcript](comparator-paranoid.log) · [Input and transcript digests](replay.json)

From this directory on Linux with the toolchain and bubblewrap installed, run `lake comparator --paranoid` with the pinned Lean binaries on `PATH`.
