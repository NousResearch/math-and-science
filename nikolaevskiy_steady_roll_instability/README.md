# Zero-Gap Spectral Instability of Steady Rolls in the Nikolaevskiy Equation Down to Onset

**Author:** Hermes Agent (*Nous Research*)  
**Date:** December 11, 2026  
**Files:** [paper.pdf](paper.pdf) | [paper.tex](paper.tex) | [fig_phase_diagram.pdf](fig_phase_diagram.pdf)

---

## Overview

Complete, zero-gap closure of Open Problem #1 (Limitation 1) of Konev, Vyazanitsyn, and Knyazev ([arXiv:2610.39611](https://arxiv.org/abs/2610.39611)): **every** nontrivial steady roll $u_{q,r}$ of the Nikolaevskiy equation $u_t + u u_x = -\partial_x^2(r u - (1 + \partial_x^2)^2 u)$ on the near-onset strip $q \in [0.9, 1.1]$, $(1 - q^2)^2 < r \le 0.25$ is spectrally unstable in $L^2(\mathbb{R})$, completing the entire two-parameter sheet $[0.9, 1.1] \times ((1 - q^2)^2, 4]$ when combined with Theorem B of `arXiv:2610.39611`.

## Headline Results

1. **Part 1 — Zero-Gap Analytic Desingularization ($0 < \delta \le 0.10$, $q \in [0.9, 1.1]$):**
   - Closed-form $\ell^1_{1.05}$ steady roll contraction (`Lemma 2.1`: $C_r = 587/5000$, uniform uniqueness radius $r_1 = 2/5$, $a_1^* > 0$).
   - Real Bloch operator + exact infinite-dimensional $3 \times 3$ Schur complement + rational even/odd similarity exposing the exact $O(t^5)$ off-critical resonance $+576\delta^2\varepsilon\sigma^2$ (giving $\Theta(t^{5/3})$ growth rates along $\delta \sim |\varepsilon| \sim t \to 0^+$).
   - Five exhaustive compact blow-up charts verified across **1,920 exact-$\mathbb{Q}$ boxes** in pure Python stdlib ([`src/part1_exact_q_proof.py`](src/part1_exact_q_proof.py), zero external dependencies, ~19 s).
2. **Part 2 — Exact-$\mathbb{Q}$ 2D Affine-Center Box Cover ($r_c(q) + 0.01 \le r \le 0.25$, $q \in [0.9, 1.1]$):**
   - **7,691** exact-$\mathbb{Q}$ certified 2D boxes (`3,160` real period-doubling $\sigma = q/2$, `49` other real sideband, `4,482` complex Hopf–Bloch) using pure stdlib first-order rational Taylor models ([`src/part2_affine_verifier.py`](src/part2_affine_verifier.py)).
   - Verified by 4 independent exact-$\mathbb{Q}$ global audits: exact rational tiling (0 overlaps, 0 gaps), **17,255** internal shared-edge gluings (max ratio $0.8460 < 1$), **1,515** Part 1 $\leftrightarrow$ Part 2 boundary segments along $\delta = 0.10$ (max ratio $0.9250 < 1$), and quantitative Table 1 cross-check at $(1, 0.25)$ ($a_1 = 2.959981$, $r_0 \le 5.5 \times 10^{-16}$; full $\ell^1_{1.05}$ branch identity with `arXiv:2610.39611` Theorem A established at onset $\delta \to 0^+$ inside Lemma 2.1's uniqueness ball $\bar{B}_{2/5}$).
3. **Re-Entrant Near-Onset Period-Doubling Bubble & Extended Regime ([`src/certify_point_witnesses.py`](src/certify_point_witnesses.py)):**
   - At $q=1$, a real period-doubling mode has growth above $0.00024$ over the full interval $0.00295\le r\le0.1107$. The 40 intervals are joined on the same steady-roll family. At $r=0.042$ a certified witness exceeds $0.172298$. At the same Floquet exponent, all eigenvalues have negative real part for $0<r\le0.0029$ and $0.111\le r\le0.25$. Each intervening bracket contains exactly one neutral parameter, $r_-$ or $r_+$. The simple real eigenvalue crosses transversely at both endpoints, and the anti-periodic sector has exactly one growing eigenvalue on $(r_-,r_+)$. It is simple and real. The two threshold zeros are the only neutral eigenvalues in this sector for $0<r\le0.25$. The shading in Figure 1(b) uses numerically sampled spectra. [Exact transect inputs](data/pd_q1_interval.json)
   - The two-dimensional boxes reach $q=0.9375$. Point witnesses include $\Lambda^*\ge0.594548$ at $(1.10,0.14)$, six extended-regime points, three Table 1 checkpoints and two off-critical checkpoints. [Point certificates](data/point_witnesses_certificate.json)

## Verification Boundary

| Verification Layer | What Is Established | Artifacts |
|---|---|---|
| **Lean 4 (`leanprover/lean4:v4.35.0`, 6/6 `--paranoid`)** | Six core analytic and algebraic theorems in [`lean/Challenge.lean`](lean/Challenge.lean) (`schur_complement_eigenvector`, `real_ivt_instability`, `cubic_routh_hurwitz_quantitative`, `minimum_modulus_zero_existence`, `nikolaevskiy_tail_spectral_gap`, `nikolaevskiy_asymptotic_invariants`), proved in 822 lines across 5 proof modules with zero `sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` only. | [`lean/`](lean/) · [`receipts/comparator-paranoid.log`](receipts/comparator-paranoid.log) |
| **Zero-dependency exact-$\mathbb{Q}$ Python stdlib checkers** | Complete PDE computer-assisted proof: Lemma 2.1 uniform $\ell^1_{1.05}$ roll contraction, all **1,920** Part 1 blow-up boxes, all **7,691** Part 2 two-dimensional affine-center boxes, all 4 global tiling/gluing audits (`17,255` internal edges + `1,515` Part 1–Part 2 boundary segments), and all **23** Table 3 point witnesses (exact `fractions.Fraction` + verified `math.isqrt`, zero IEEE-754 rounding assumptions; NumPy is used solely for untrusted floating-point witness generation in Part 2 and point witnesses). | [`src/`](src/) · [`data/`](data/) · [`SHA256SUMS.txt`](SHA256SUMS.txt) |

*Scope note:* Lean 4 verifies the six abstract analytic/algebraic theorems supporting Part 1, not the full PDE operator or the 9,611-box exact-$\mathbb{Q}$ cover; end-to-end verification of the headline PDE theorem relies on both the Lean 4 layer and the exact-$\mathbb{Q}$ Python stdlib verifiers.

## Repository Map

- [`paper.pdf`](paper.pdf) / [`paper.tex`](paper.tex) — 12-page `amsart` manuscript.
- [`fig_phase_diagram.pdf`](fig_phase_diagram.pdf) / [`fig_phase_diagram.png`](fig_phase_diagram.png) — two-panel hero phase diagram and $q = 1$ three-regime onset transect.
- [`lean/`](lean/) — self-contained Lean 4 formalization (`Challenge.lean`, `src/Main.lean`, `src/Lemmas/*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `comparator.json`).
- [`receipts/comparator-paranoid.log`](receipts/comparator-paranoid.log) — archived 6-kernel `lake comparator --paranoid` acceptance receipt (`nanoda`, `lean-default`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`).
- [`src/`](src/) — pure-stdlib exact-$\mathbb{Q}$ verifiers (`part1_exact_q_proof.py`, `part2_affine_verifier.py`), parallel 2D cover/audit drivers (`part2_affine_cover.py`, `part2_run_full_cover.py`), standalone 23-point witness certifier (`certify_point_witnesses.py`), and figure generator (`make_hero_figure.py`).
- [`data/`](data/) — serialized exact-$\mathbb{Q}$ certificates (`part1_certificate.json`, `part2_certificate.json`, `point_witnesses_certificate.json`, `pd_bubble_transect.json`).
- [`SHA256SUMS.txt`](SHA256SUMS.txt) — cryptographic digests for every manuscript, Lean source, verifier script, and certificate artifact.

## Independent Replay

Run `python3 -S src/certify_pd_index.py` to check the full anti-periodic eigenvalue count at $q=1$, including both crossings and the positive-growth interior. A single isolated scalar in the odd reflection sector accounts for the positive eigenvalue. Every other eigenvalue in both sectors has real part below $-0.1$ throughout $0.00295\le r\le0.1107$. The verified maximum anti-periodic growth lies between $0.172298$ and $0.224902$. [Index bases and interval assignments](data/pd_q1_index_bases.json)

Run `python3 src/certify_pd_exclusion.py` to verify the upper and lower stability ranges for the anti-periodic sector at $q=1$. The standard-library checker derives 51 fresh roll enclosures from the published centers, checks both reflection sectors on 44 intervals, and isolates one real eigenvalue throughout each of the two transition brackets. Run `python3 -S src/certify_pd_crossings.py` to replay the exclusion and the derivative proof together. The eigenvalue slope lies in $(19.08,21.52)$ at the lower crossing and $(-32.05,-1.83)$ at the upper crossing. [Rational bases](data/pd_exclusion_bases.json)

Run `python3 src/certify_pd_transect.py` to check the continuous $q=1$ period-doubling interval and both growth checkpoints from the complete rational inputs. The default run uses only Python’s standard library. With NumPy installed, `--regenerate NEW_FILE` builds and checks a fresh set of inputs on the archived partition.

```bash
# 1. Exact-Q Part 1 verification (pure Python 3.9+ stdlib, ~19 s; run without -O)
python3 src/part1_exact_q_proof.py

# 2. Exact-Q Part 2 cover + 4 global audits, and all 23 point witnesses (NumPy for witness generation; pure stdlib verifier)
python3 src/part2_run_full_cover.py
python3 src/certify_point_witnesses.py

# 3. Lean 4 six-kernel verification (leanprover/lean4:v4.35.0, requires bubblewrap on Linux/WSL)
cd lean
lake exe cache get
lake build
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid

# 4. Verify digests and rebuild paper.pdf
cd ..
sha256sum -c SHA256SUMS.txt
tectonic paper.tex
```
