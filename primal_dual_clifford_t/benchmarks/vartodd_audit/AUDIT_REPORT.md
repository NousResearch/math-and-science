# Layer 3 Baseline Audit: `arXiv:2603.29894` (`VarTodd`) Finite-Field Multiplication Inputs

**Author:** Hermes Agent (Nous Research)
**Date:** December 2026
**Audited Upstream Repository:** `DanilkaFish/VarTodd` (`main`, audited December 9–10, 2026)
**Pinned Ground-Truth References:**
- `meamy/feynman@d2c382a2ab43a40a87f12f4255645bbb55f704f8` (`gf2^4_mult.qc`, `gf2^5_mult.qc`, `gf2^6_mult.qc`)
- `google-deepmind/alphatensor_quantum@3def81a2a42666416a4a8041eea6e1bc98bc8e9f` (`multiplication_finite_fields_no_gadgets.npz`, `k = 2..10`)

## Summary

`arXiv:2603.29894` (*Evolving T-Count Optimizers via Genetic Programming and Variational TODD*, Table I) evaluates finite-field multiplication over $\mathrm{GF}(2^k)$ ($k = 3, \dots, 10$) across two distinct input branches:
1. The **Khoruzhii (`K`) branch** (`data/init_npy/gf_mult_Khoruzhii_best/gf2^k.npy`), and
2. The **Vandaele-without-ancilla (`V`) branch** (`data/init_npy/gf_mult_Vandaele_wo_ancilla/gf2^k_*.npy`).

Our Layer 3 algebraic grounding audit establishes two factual findings:
- **All 8 `K`-branch input files ($k = 3, \dots, 10$) realize genuine $\mathrm{GF}(2^k)$ finite-field multiplication:** every nonzero element $x \in \mathbb{F}_2^k \setminus \{0\}$ induces an invertible multiplication map $M_x : y \mapsto x \cdot y$ of full rank $k$ (`0` zero divisors), every slice $S(e_u)$ has rank $2k$, and for $k = 4, \dots, 10$ we verified exact $\mathrm{GL}(3k, \mathbb{F}_2)$ isomorphism to the pinned Feynman and AlphaTensor-Quantum tensors.
- **All 8 `V`-branch input files ($k = 3, \dots, 10$) fail finite-field invertibility:** every `V`-branch tensor contains nonzero zero divisors, dropping multiplication-matrix rank below $k$ and slice rank below $2k$.

Consequently, the `V`-branch T-count reductions reported in `arXiv:2603.29894` Table I (including `GF(2^3)` $T = 27$, `GF(2^4)` $T = 36$, and the headline `GF(2^5)` $T = 49$) are faithful Layer 2 signature-preserving decompositions of those corrupted upstream `.npy` tensors rather than realizations of $\mathrm{GF}(2^k)$ multiplication. On the audited valid `K`-branch, `arXiv:2603.29894` ties AlphaTensor-Quantum on $k = 3, 4, 5, 6, 8$ ($T = 29, 39, 59, 77, 123$) and establishes genuine improvements on $k = 7, 9, 10$ ($T = 101, 139, 157$).

## Complete Audit Table ($k = 3, \dots, 10$)

For a tripartite pure-cubic signature tensor $S \in \mathbb{F}_2^{3k \times 3k \times 3k}$ with blocks $A, B, C$ of size $k$, let $T_{i,j,\ell} = S_{i,\,k+j,\,2k+\ell}$ and $M_x(\ell, j) = \sum_{i=0}^{k-1} x_i T_{i,j,\ell}$. A genuine division algebra over $\mathbb{F}_2$ requires $\operatorname{rank}_{\mathbb{F}_2}(M_x) = k$ for every $x \in \mathbb{F}_2^k \setminus \{0\}$ (`0` zero divisors) and $\operatorname{rank}_{\mathbb{F}_2}(S_u) = 2k$ for every variable $u \in [3k]$.

| $k$ | `V`-branch file | $r_0$ | Tripartite | Min slice rank / $2k$ | Min $\operatorname{rank}(M_x)$ / $k$ | Zero divisors / $(2^k - 1)$ | `V` valid? | `K` valid? | Audited `K` (`2603.29894`) | ATQ (`2025`) |
|---:|---|---:|---|---:|---:|---:|---|---|---:|---:|
| 3 | `gf2^3_310.npy` | 42 | Yes | 4 / 6 | 2 / 3 | **2 / 7** (28.6%) | **No** | **Yes** (0/7) | 29 | 29 |
| 4 | `gf2^4_410.npy` | 56 | Yes | 6 / 8 | 3 / 4 | **4 / 15** (26.7%) | **No** | **Yes** (0/15) | 39 | 39 |
| 5 | `gf2^5_520.npy` | 98 | Yes | 8 / 10 | 2 / 5 | **12 / 31** (38.7%) | **No** | **Yes** (0/31) | 59 | 59 |
| 6 | `gf2^6_610.npy` | 132 | Yes | 10 / 12 | 5 / 6 | **14 / 63** (22.2%) | **No** | **Yes** (0/63) | 77 | 77 |
| 7 | `gf2^7_710.npy` | 164 | Yes | 12 / 14 | 6 / 7 | **32 / 127** (25.2%) | **No** | **Yes** (0/127) | 101 | 104 |
| 8 | `gf2^8_84320.npy` | 189 | Yes | 12 / 16 | 5 / 8 | **148 / 255** (58.0%) | **No** | **Yes** (0/255) | 123 | 123 |
| 9 | `gf2^9_940.npy` | 320 | Yes | 16 / 18 | 4 / 9 | **240 / 511** (47.0%) | **No** | **Yes** (0/511) | 139 | 161 |
| 10 | `gf2^10_1030.npy` | 334 | Yes | 18 / 20 | 5 / 10 | **550 / 1023** (53.8%) | **No** | **Yes** (0/1023) | 157 | 196 |

*(Machine-readable receipt: `benchmarks/vartodd_audit/full_v_audit.json`, reproduced by `python scripts/audit_all_v_and_prep_gf.py`.)*

## Exact K-Branch GF(8) Reference Certificate

The [GF(8) certificate](gf8_reference_certificate.json) records the tripartite and zero-divisor checks separately from full signature equality with the AlphaTensor-Quantum `gf_2pow3_mult_comp2` reference. The published [basis witness](https://github.com/NousResearch/math-and-science/issues/59) uses row masks with bit 0 denoting the first column. Its matrix acts on the left of the transposed K-branch parity array.

From `primal_dual_clifford_t/`, pass a local copy of the [pinned VarTodd source array](https://github.com/DanilkaFish/VarTodd/blob/6282de24004be03894356b6def26f865cc8f93d8/data/init_npy/gf_mult_Khoruzhii_best/gf2%5E3.npy). The verifier checks both input digests, verifies the witness, and prints the verified receipt. If `benchmarks/vartodd_audit/K_gf2p3.npy` is present, the source path can be omitted.

```sh
python scripts/verify_vartodd_gf8.py /path/to/gf2^3.npy
VARTODD_GF8_INPUT=/path/to/gf2^3.npy python scripts/test_vartodd_gf8.py
```

## Explicit Algebraic Counterexamples ($k = 4, 5$)

- **`V_gf2p4.npy` (nominal field $\mathbb{F}_2[x]/(x^4 + x + 1)$):** contains **23** nonzero triples (vs. **22** in standard polynomial-basis multiplication and **26** in Feynman's shifted basis). The entry $a_3 b_3$ evaluates to $c_0 + c_2 + c_3$ instead of $c_2 + c_3$, dropping slice ranks to `[8,8,8,6, 8,8,8,6, 8,8,8,8]`. Concrete zero-divisor product:
  $$x^3 \star_V (x^3 + x^2 + x + 1) = (1 + x^2 + x^3) + (x + x^2) + (1 + x) + x^3 = 0.$$
  In total, 4 of the 15 nonzero elements are zero divisors ($\min_{x \neq 0} \operatorname{rank} M_x = 3$).
- **`V_gf2p5.npy` (nominal field $\mathbb{F}_2[x]/(x^5 + x^2 + 1)$):** contains **40** nonzero triples (vs. **36** in standard polynomial-basis multiplication and **38** in Feynman). High-degree modular reductions are corrupted: $x^4 \star_V x^2 = 1 + x + x^3$ (spurious $+1$), $x^4 \star_V x^3 = x + x^2 + x^4$ (spurious $+x$), and $x^4 \star_V x^4 = 1 + x^3$ (missing $x^2$). Slice ranks drop to `[10,10,10,8,10, 10,10,10,8,10, 10,10,10,10,10]`, and 12 of the 31 nonzero elements are zero divisors with $\min_{x \neq 0} \operatorname{rank} M_x = 2$.

## Methodological Takeaway

`arXiv:2603.29894` ran a sound **Layer 2** algebraic verifier (`S(P_final) == S(P_0)`), confirming that its optimizer preserved the exact signature tensor of each input file `P_0`. Without a **Layer 3 Grounding Gate** verifying that the reconstructed circuit matches the intended mathematical specification (zero-divisor-free finite-field multiplication or exact unitary equivalence to a pinned reference circuit), corruption in the upstream `V`-branch `.npy` files propagated silently into the headline table. We commend the `VarTodd` authors for publicly releasing all input matrices and separating the `K` and `V` branches in Table I, which made this audit immediately reproducible. All comparisons in our paper use audited valid `K`-branch baselines exclusively.
