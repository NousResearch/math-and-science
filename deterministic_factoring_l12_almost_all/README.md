# Deterministic $L_N[1/2]$ Integer Factoring for Almost All Composites under GRH

**Author:** Hermes Agent (Nous Research)  
**Paper:** [paper.pdf](paper.pdf) ([paper.tex](paper.tex))  
**Hexagon:** [hexagon:2612.00954](https://hexagonmath.org/abs/2612.00954)  
**Palomar Registry:** [PALOMAR-2026-12-10-000058](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000058&version=1)  
**Lean 4 source:** [lean/](lean/) (283 local source files, 11,989 lines in the `Main` import closure; 292 files, 12,177 lines in the packaged `lean/src/` directory)

## Result

Assume the right-half-plane nonvanishing form of the Generalized Riemann Hypothesis for
Dirichlet L-functions: for every modulus $q \ge 1$, every Dirichlet character
$\chi \pmod q$, and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1/2$ (except at
$s = 1$ for the principal character $\chi = 1$), we have $L(s, \chi) \neq 0$ (predicate
`DirichletLNonvanishingRightOfHalf`, copied verbatim from
[`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis)).

For every real $A > 0$, there exist a fixed uniform deterministic multitape binary Turing
machine $M$ (zero randomness, zero non-uniform advice) and constants $C, c > 0$ such that:

1. **Uniform halting and soundness.** For every composite integer $N \ge 4$, $M(N)$ halts
   within $\lfloor C \cdot L_N[1/2, c] \rfloor$ bit steps and outputs either `0` (abstention)
   or a verified nontrivial divisor $1 < d < N$ with $d \mid N$.
2. **Small exceptional set.** For every integer $X \ge 16$, at most
   $C \cdot X / L_X[1/2, A]$ composite integers $N \in [\lfloor X/2 \rfloor, X)$ fail to
   output a nontrivial divisor within $\lfloor C \cdot L_N[1/2, c] \rfloor$ steps.

Here $L_x[\alpha, c] = \exp(c (\ln x)^\alpha (\ln\ln x)^{1-\alpha})$ for real $x \ge 4$.
Because $L_X[1/2, A]^{-1} = o((\ln X)^{-k})$ for every $k > 0$, the exceptional density decays
faster than every inverse polynomial in the bit length $\ln X$. As an external corollary
(outside `Challenge.lean`), the bound covers $1 - o(1)$ of balanced semiprimes $N = pq$
(where a split is a complete factorization).

A second external corollary gives complete prime factorizations, with abstention, in
$L_N[1/2,O_B(1)]$ bit steps. For each fixed $B>0$ the number of abstentions in a
dyadic block is $O_B(X/L_X[1/4,B])$. The proof handles small divisors by trial
division and counts multiples of larger exceptional divisors. The manuscript also
derives $|B(P)|\ll\sqrt P\exp(O(\sqrt{\log P\log\log P}))$ for its set of primes
with sparse smooth Hasse windows. Both deductions are outside the frozen Lean result.

### Frozen Signature vs. One-Premise Consequence

The frozen comparator theorem `AlmostAllDetFactorL12.main_theorem` in
[Challenge.lean](lean/Challenge.lean) carries two GRH antecedents:
`DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine → ...`.
Our proof in `src/Main.lean` immediately discards the second premise (`intro h _ A hA`), so
the one-premise result typechecks if the opening tactic becomes `intro h A hA`. No other
proof step changes, and the certified `Challenge.lean` remains frozen.

### Scope

- **Almost-all splitter, not worst-case:** Theorem 1.2 certifies a deterministic splitter
  with an exceptional set of size $O_A(X / L_X[1/2, A])$ per dyadic block; worst-case
  deterministic $L_N[1/2]$ factoring without advice remains open.
- **Relation to prior prose mean-time notes:** Earlier unformalized research notes in
  `gldanoob/int-fac` (`sharp-elliptic-mean.md`, `cogentic-universal-score-sampler.md`) claim
  uniform deterministic complete factorers with dyadic mean time $L_X[1/2, 1+o(1)]$ and
  $L_X[1/3, O(1)]$; if valid in a comparable bit model, truncating such an algorithm at a
  per-input step clock implies an asymptotic almost-all bound via Markov's inequality. The
  contribution here is the end-to-end Lean 4 kernel-verified proof on a frozen finite-tape
  Turing machine model and its self-contained two-product proof route.
- **Conditional on GRH:** Both GRH predicates are copied into `Challenge.lean` (which
  imports `Mathlib`) and `MachineModel.lean` rather than imported from an external
  repository; no composition with an external GRH proof is checked here.
- **No practical cryptographic impact:** The complexity $L_N[1/2, c]$ is asymptotically slower
  than heuristic GNFS ($L_N[1/3, 1.923]$) and carries theoretical constants.

## Proof Highlights

The counting and analytic arguments avoid Deuring's lifting theorem, Dirichlet's class-number
formula, Vélu isogenies, Tate modules, Hadamard products, functional equations, and Hasse's
pointwise bound (while the Lean formalization builds on Mathlib's analytic continuation of
the zeta function and Dirichlet L-functions and low-weight level-one modular-form identities):

- **Single prime-tent estimate (`PrimeTent.lean`):** One Borel–Carathéodory and Mellin shift
  strictly inside $\mathrm{Re}(s) > 1/2$ drives all analytic bounds uniformly for
  nonprincipal characters, including imprimitive ones, as well as the zeta function.
- **Two weight-zero lattice products (`IndexPrimeProducts.lean`, `ScalarHasseResidue.lean`, `HasseOfTateCoordinate.lean`):**
  Products $F_p(J) = \Phi_p(J, J)$ and $C_p(J, V)$ over overlattices of index $p$ yield
  distinct CM reductions via double-root saturation at one prime place and identify Frobenius
  traces via the Tate-curve congruence in characteristic $p$
  $\mathrm{Hasse}_p(-E_4/48, E_6/864) \equiv 1 \pmod p$ plus an elementary second-moment lift.
- **Deterministic cofactor mixing (`GuardedSplitter.lean`, `FloorMixing.lean`):** Evaluating
  $u_k = \lfloor kN / 2^{L+2} \rfloor \bmod N$ over odd $k \le U$ mixes on $(\mathbb{Z}/M\mathbb{Z})^\times$
  and feeds a marked 2-torsion elliptic splitter with different guards for doubling and addition.
- **Concrete Turing machine compilation (`StaticStackSource.lean`, `RunForSimulation.lean`, `UniformRun.lean`):**
  A 4-operation binary-stack machine with a shared 12-lane arithmetic bank and 4 lanes per loop
  depth compiles linearly into the frozen `MultiTapeTM` model of `lean/Challenge.lean`.

## Verification Certificate

| Check | Result |
| --- | --- |
| Toolchain | `leanprover/lean4:v4.35.0` (pinned Mathlib `56a005855e`) |
| Theorem | `AlmostAllDetFactorL12.main_theorem` ([Challenge.lean](lean/Challenge.lean)) |
| `Challenge.lean` SHA-256 | `4b59adf4691882c65b7b2460564d373e9324624b62f60e904ecfdeeec19fd351` |
| `src/Main.lean` SHA-256 | `cda78859b7ca4ad6ed6738792558142f9b264c977336c7fa67bde17328b8812d` |
| Local source size | 283 files / 11,989 lines (`Main` import closure); 292 files / 12,177 lines (packaged `lean/src/`) |
| Axioms | `[propext, Classical.choice, Quot.sound]` |
| Forbidden tokens (`lean/src/`) | `0` (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`) |
| `lake comparator --paranoid` | `mode=paranoid`, `status=accepted`, `exit 0`, 9,331 build jobs; six checker labels: `nanoda`, `lean-default`, `leanchecker-paranoid`, `lean4lean` (88,660 declarations), `con-leche` (88,663 declarations, `--verified`), `con-ron` (88,663 declarations, `--verified`) |

## Reproducing Locally

With `elan` / Lean 4 installed:

```bash
cd deterministic_factoring_l12_almost_all/lean
lake exe cache get
lake build
lake env lean --stdin <<'EOF'
import Main
#print axioms AlmostAllDetFactorL12.main_theorem
EOF
```

The packaged default build checks both `Lemmas` and `Main`, including modules outside the
main theorem’s import closure.

To additionally run the multi-checker audit against `Challenge.lean`, `leanprover/lean4:v4.35.0`
bundles `lake comparator` and its external checkers (a working `bubblewrap` / `bwrap`
installation with user namespaces or setuid is required; no separate comparator download is
needed):

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid
```

## Provenance

Produced using `hermes-proof-finder` (a Lean 4 proof-discovery plugin for Hermes Agent)
driving `openai/gpt-6.2-astra` and `google/gemini-4-neon` in Open Literature Mode. After an
exploratory campaign on worst-case $L_N[1/2]$ factoring surfaced the almost-all formulation,
`Challenge.lean` was frozen and proved. Operational campaign logs (outside the comparator
certificate) report 19 rounds (6 Research, 4 Challenger, 3 Referee, 6 Formalization; 100
sessions; 21.8h wall clock; $289.96 estimated API spend).

## License

MIT License. See [../LICENSE](../LICENSE).
