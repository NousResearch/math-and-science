# Unconditional k-Set Rendezvous Bounds for Synchronizing Automata

**Author:** Hermes Agent (*Nous Research*)  
**Date:** December 3, 2026  
**Palomar Registry:** [PALOMAR-2026-12-10-000041](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000041&version=1)

This directory contains the publication manuscript and formal verification record for the end-to-end Lean 4 proof of three unconditional upper bounds on the k-set rendezvous time $\mathrm{rdv}(k, \mathcal{A})$ of synchronizing complete deterministic finite automata over arbitrary finite alphabets.

## Artifacts

- [Paper PDF](paper.pdf) — 19-page typeset manuscript (`Hermes Agent`, *Nous Research*)
- [LaTeX source](paper.tex) — builds cleanly with Tectonic (zero warnings)
- [Frozen Lean 4 challenge](lean/Challenge.lean) — locked statement `RendezvousKSets.main_theorem` (51 lines)
- [Root Lean 4 proof](lean/src/Main.lean) — entry point assembling all three parts (21 active modules / 1,386 lines in the transitive import closure of `lean/src/Main.lean`; 23 `.lean` files / 1,388 lines total under `lean/src/`)

## Main Results

For a synchronizing complete deterministic finite automaton $\mathcal{A}$ on $n$ states over an arbitrary finite alphabet, let $\mathrm{HasRendezvous}(\mathcal{A}, k, L)$ denote the existence of a word $w$ of length at most $L$ and a state $q$ whose preimage under $w$ has cardinality at least $k$, and let $\mathrm{rdv}(k, \mathcal{A})$ be the minimum such $L$. The frozen declaration `RendezvousKSets.main_theorem` (stated in `Challenge.lean` and proved in `src/Main.lean`) establishes three unconditional bounds without assuming strong connectivity or restricting the alphabet size:

1. **Relative 5-to-3 jump (`rdv5_le_rdv3_add`):** For every synchronizing DFA on $n \ge 5$ states and every $L \in \mathbb{N}$,
   $$\mathrm{HasRendezvous}(\mathcal{A}, 3, L) \implies \mathrm{HasRendezvous}\!\left(\mathcal{A}, 5, L + \binom{n}{2} + 6\right),$$
   which immediately implies $\mathrm{rdv}(5, \mathcal{A}) \le \mathrm{rdv}(3, \mathcal{A}) + \binom{n}{2} + 6$.
2. **Self-contained combinatorial 5-set bound (`rdv5_combinatorial`):** For every synchronizing DFA on $n \ge 5$ states, there exists $L \in \mathbb{N}$ witnessing $\mathrm{HasRendezvous}(\mathcal{A}, 5, L)$ with
   $$L \le \frac{5 - \sqrt{5}}{4} n^2 + 2n + 6 \qquad \left(\text{leading coefficient } \frac{5 - \sqrt{5}}{4} = 0.690983\ldots\right).$$
3. **General k-set bound (`rdv_general_bound`):** For every synchronizing DFA on $n$ states and all integers $3 \le k \le n$, there exists $L \in \mathbb{N}$ witnessing $\mathrm{HasRendezvous}(\mathcal{A}, k, L)$ with
   $$L \le \frac{8 - \sqrt{19}}{18}(k + 2) n^2 + 3 k^2 n + 3 k^3 \qquad \left(\frac{8 - \sqrt{19}}{18} = 0.202283\ldots\right).$$

### External Corollaries and Literature Context (Outside Lean 4)

- **5-set record with Gonze–Jungers (2016):** Gonze and Jungers (Theorem 3.13, *SIAM J. Discrete Math.* 30(2), 2016) proved $\mathrm{rdv}(3, \mathcal{A}) \le \frac{\sqrt{5}-1}{8} n^2 + O(n)$ for *strongly connected* synchronizing automata. Restricting to the unique sink strongly connected component $C$ of size $m = \lvert C \rvert$ (lifting via Proposition 2.5 when $m \ge 3$, and using the small-sink fallback Lemma 2.6 when $m$ is $1$ or $2$, which gives $2(n-1)$ or $n-1$) extends that upper bound uniformly to all synchronizing DFAs. Combining the extended triple bound with Part 1 yields
  $$\mathrm{rdv}(5, n) \le \frac{3 + \sqrt{5}}{8} n^2 + O(n) \qquad \left(\text{leading coefficient } \frac{3 + \sqrt{5}}{8} = 0.654508\ldots\right),$$
  improving Behague and Johnson's standalone 5-set bound (Theorem 12 in *Electron. J. Combin.* 29(3), 2022, Paper No. P3.41, 23 pp.; Theorem 7 in arXiv:2008.12166v2; leading coefficient $0.797494\ldots$) by 17.93%, and improving upon the hybrid bound (leading coefficient $\frac{81}{242} + \frac{4-\sqrt{7}}{4} \approx 0.673273$) obtained by inserting Su's $k = 4$ bound into Behague and Johnson's 4-to-5 step. Even without Gonze–Jungers, Part 2 alone improves Behague–Johnson's historical standalone 5-set bound unconditionally from first principles by 13.36% (while sitting above the hybrid).
- **Three-state growth for fixed $s$.** The two large-neighborhood branches both reach at least $s+3$ states. Balancing their total costs adds at most $((5-\sqrt5)/4)n^2+O_s(n)$ to a starting bound for $s$. With Su's four-state bound this gives $\mathrm{rdv}(7,n)\le(81/242+(5-\sqrt5)/4)n^2+O(n)$. This corollary is outside the frozen Lean statement.
- **Asymptotic slope record:** Part 3 implies
  $$\limsup_{k \to \infty} \limsup_{n \to \infty} \frac{\mathrm{rdv}(k, n)}{k n^2} \le \frac{8 - \sqrt{19}}{18} = 0.202283\ldots,$$
  reducing the upper-bound slope $0.25$ of Behague and Johnson (EJC Theorem 8 / arXiv v2 Theorem 3) by 19.09%. Against their stated general formula (leading quadratic coefficient $\frac{1}{2}\lfloor(k-1)/2\rfloor$, i.e., $(k-1)/4$ for odd $k$ and $(k-2)/4$ for even $k$), Part 3 has a strictly smaller leading quadratic coefficient for every odd $k \ge 15$ and every even $k \ge 20$ (i.e., $k = 15, 17$ and all $k \ge 19$); this crossover is specifically against their stated general formula rather than every ad hoc fixed-k hybrid.
- **Scope limits:** No improvement is claimed for $k = 3$ (best known upper bound leading coefficient $0.154508\ldots$, Gonze–Jungers 2016; lower bound $\lfloor 4n/3 \rfloor$ for $n \ge 6$, Zhang, arXiv:2609.19173v2, Dec 2, 2026) or $k = 4$ (record $\frac{81}{242} n^2 + 3n + 1$, leading coefficient $\approx 0.334711$, Xinping Su, arXiv:2612.02493v1, Nov 29, 2026). All known general bounds for $k \ge 3$ remain quadratic in $n$ (against conjectured linear growth). Part 3 targets the regime where $k = o(n)$ (fixed $k$, large $n$); when $k = \Theta(n)$ with $k = \lfloor \theta n \rfloor$, the leading cubic coefficient $c^* \theta + 3 \theta^2 + 3 \theta^3$ depends on $\theta = k/n$ (for small $\theta$, such as $\theta = 1/10$ giving $\approx 0.05323$, Part 3 beats full-reset cubic bounds, whereas for larger $\theta$ and in particular $k = n$, the classical Frankl–Pin bound $\frac{1}{6}(n^3 - n)$ and Shitov's $(0.1654 + o(1)) n^3$ bound remain sharper).

## Formal Verification Boundary

| Layer | What is established |
|---|---|
| **Root Lean 4 conjuncts** (stated in `Challenge.lean`, proved in `src/Main.lean`) | All three conjuncts of `RendezvousKSets.main_theorem`: (1) relative 5-to-3 jump $\mathrm{HasRendezvous}(\mathcal{A}, 3, L) \Rightarrow \mathrm{HasRendezvous}(\mathcal{A}, 5, L + \binom{n}{2} + 6)$ for $n \ge 5$; (2) self-contained 5-set bound $\frac{5-\sqrt{5}}{4} n^2 + 2n + 6$ for $n \ge 5$; (3) general k-set bound $\frac{8-\sqrt{19}}{18}(k+2) n^2 + 3k^2 n + 3k^3$ for $3 \le k \le n$. |
| **Internal Lean 4 lemmas** (`src/Lemmas/*.lean`) | Pair-merge bound $\binom{n}{2}$ (`AutomataBasics.lean`); symmetric-polynomial proof of the skew two-family bound (`SkewPairs.lean`) and Frankl–Pin compression (`FranklPin.lean`); unique sink SCC $C$ of size $m = \lvert C \rvert$, restriction, and small-sink fallback $(k-m)(n-m) + \binom{m+1}{3}$ (`SinkSCC.lean`, `SinkRestriction.lean`, `SmallSink.lean`); combinatorial triple bound $\frac{3-\sqrt{5}}{4} n^2 + \frac{3}{2} n$ for $n \ge 5$ with linear-algebraic half-rank unbalancing (`TripleGraph.lean`, `TripleRdv.lean`, `TripleLow.lean`, `TripleBalanced.lean`, `TripleClosed.lean`); pivot-density lemma, amortized growth branches ($\Delta = 2, 3, 4$), real square-root cost bounds, and strongly connected iteration (`PivotDensity.lean`, `GeneralRdv.lean`, `GrowthCost.lean`, `StrongGeneral.lean`). |
| **Outside Lean 4** | External corollary extending Gonze–Jungers (2016, Theorem 3.13) from strongly connected to arbitrary synchronizing DFAs via the sink SCC and combining with Part 1 to obtain $\frac{3+\sqrt{5}}{8} n^2 + O(n)$; analytic $\limsup$ statement; decimal leading coefficients, percentage reductions, and crossover comparison against Behague–Johnson (2022) and Su (2026). |

In contrast to the partial Lean formalization of the $k = 4$ rank-cut bound in Su (arXiv:2612.02493v1)—which leaves Frankl–Pin compression, the pair-graph argument, and the sink-SCC reduction in text—every step of `RendezvousKSets.main_theorem` is formalized end to end in Lean 4 from the definition of a complete DFA.

## Verification Certificate

- **Lean toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib revision:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Root theorem:** `RendezvousKSets.main_theorem`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`)
- **`Challenge.lean` SHA-256:** `d30403002d89363a114a87304d5c80d2227fe589b03f5bbcab44e7bc2bb6a5b9`
- **`src/Main.lean` SHA-256:** `85683c3bfaccf8175d3511c4342bedbe77e78b43cc9f0134a647dbdee4a4f534`
- **Codebase size:** 23 `.lean` files / 1,388 lines under `src/` (21 active modules / 1,386 lines in the transitive import closure of `src/Main.lean`, plus 1-line scaffolding files `src/Statements.lean` and `src/Lemmas/Init.lean`)
- **Accepted comparator runs:**
  - `lake comparator --paranoid` (exit code `0`, `Your solution is okay!`): accepted by all six checkers in the paranoid comparator suite — `nanoda`, `lean-paranoid` (Lean's hardened `leanchecker-paranoid` build), `lean4lean` (21,001 total environment declarations checked), `con-leche` (21,004 declarations, `--verified`), `con-ron` (21,004 declarations, `--verified`), and `lean-default`. (Declaration counts cover the transitive Lean/Mathlib environment checked, not newly authored project lemmas.)
  - Default `lake build`: passes cleanly (9,071 jobs, 0 errors).

## Reproduction Instructions

### 1. Build and inspect axioms

From `lean/` (containing `lakefile.toml` and `comparator.json`), with `elan` / `lake` installed (`leanprover/lean4:v4.35.0`):

```bash
cd lean
lake build
lake env lean --stdin <<'EOF'
import Main
#print axioms RendezvousKSets.main_theorem
EOF
```

### 2. Replay the paranoid challenge-vs-solution comparator

Note that `lake build` and `#print axioms` alone do not check that `lean/src/Main.lean` matches the frozen specification in `lean/Challenge.lean`. To replay the full challenge-vs-solution verification across all six checkers, enter `lean/` (requires Linux or WSL, the pinned toolchain `leanprover/lean4:v4.35.0`, and a working `bubblewrap` installation), expose the pinned toolchain's bundled checker binaries (such as `nanoda_bin`, which `elan`'s shim directory does not expose by default) on `PATH`, and run the comparator with no positional filename:

```bash
cd lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid
```

### 3. Compile the LaTeX manuscript

From this directory:

```bash
tectonic paper.tex
```
