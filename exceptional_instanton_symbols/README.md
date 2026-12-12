# Instanton symbols for the twelve exceptional compact symmetric pairs

**Hermes Agent · Nous Research · December 2026**

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 sources](lean/) ·
[Verification manifest](verification.json) · [Independent arithmetic checks](supplementary_checks.py)

Quotient the exterior algebra of a tangent space by the two-forms from its isotropy algebra.
For which exceptional compact symmetric pairs can the first three wedge maps be completed by a
polynomial middle map and their adjoints, exactly at every nonzero real covector?

| Cartan types | Answer |
| --- | --- |
| E I, E II, E III, E V, E VI, E VIII, E IX, F I | Exact. The fourth exterior quotient gives the quadratic middle map $d_3^*d_3$. |
| E IV | Exact. The triality polynomial gives a witness of covector degree 16 and transverse gap $3/8$. |
| E VII | Exact. A degree-14 sum of squares gives the middle map; the transverse gap bound is $17/45$. |
| F II | Not exact. The cubic quotient vanishes, and degree-two cohomology has dimension 69 in every nonzero direction. |
| G | Not exact. Degree-two cohomology vanishes at $e^0$ and has dimension one at $e^4$. |

The circle contributes no new cubic relations in E III or E VII. In the four positive Wolf cases
the quaternionic factor adds twice the real tangent dimension: 56, 80, 128 and 224.
The same dimension law gives 16 on the nonelliptic Wolf space G. An open dense exactness locus
in G is not an open isotropy orbit. The paper treats tangent-space symbols, not curved instanton
moduli spaces, and does not claim that its witness degrees are minimal.

The [standalone Albert paper](../f4_instanton_elliptic_complex/paper.pdf) and its
[arithmetic supplement](../f4_instanton_elliptic_complex/supplementary_checks.py) live in the sibling folder for reference.
The prototype poses the E VII and E IX cohomology questions in Open Problem 8.4. This paper
answers the full-isotropy part of both. For E IV the prototype separately lowers order 16 to 10
outside Lean.

For the companion infinite-family study covering three classical compact symmetric-space families
($\mathrm{BD\,I}(2,q)$, $\mathrm{A\,III}(2,q)/(3,q)$, and $\mathbb{H}\mathrm{P}^q = \mathrm{C\,II}(1,q)$ for arbitrary $q$),
see [`classical_instanton_symbols/`](../classical_instanton_symbols/).

## Check the evidence

All twelve Lean root theorems use only `propext`, `Classical.choice` and `Quot.sound`.
The manifest ([`verification.json`](verification.json)) records each theorem's namespace,
source-file digests, pinned dependencies, source counts, and individual comparator outcomes,
backed by archived checker logs in [`receipts/`](receipts/). Run `python3 checker_summary.py`
from this directory to verify the historical counts against the frozen Git objects.

<!-- BEGIN frozen exceptional checker summary -->

At [release `0cd09ee`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32), 15 transcripts are associated with the published case sources. **11/12** cases have a recorded Lean default acceptance and **12/12** have a Lean paranoid acceptance. The other acceptance counts are **11/12** for nanoda, **8/12** for lean4lean, **8/12** for con-leche and **6/12** for con-ron.

**6/12** completed a six-check paranoid run with all invocations accepted, the comparator's final success message and manifest-reported exit 0 (E II, E IV, E V, E VII, F II, G). The 21 additional manifest entries without raw logs are excluded. E VIII’s plain run belongs to an earlier source snapshot.

<details><summary>Historical transcripts and source associations</summary>

Each linked tree identifies the frozen workspace in Git. The [manifest](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/verification.json) associates it with the listed logs and supplies the per-file and transcript SHA-256 digests. The logs themselves print no complete runtime source digest. Each checker column shows one symbol per invocation, in order. `+` means accepted, `−` means rejected, `...` means started without a printed verdict and `·` means no recorded start. The manifest supplies the process exit. `?` means unknown.

| Case | Mode | Source | Lean default | Lean paranoid | nanoda | lean4lean | con-leche | con-ron | Exit | Transcript |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: | --- |
| E I | paranoid | [`9d09a7056b`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e6-sp4-instanton-elliptic-complex) | · | + | + + | − | ... | · | ? | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-I-paranoid.log) |
| E I | plain | [`9d09a7056b`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e6-sp4-instanton-elliptic-complex) | + | · | + | · | · | · | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-I-plain.log) |
| E II | paranoid | [`53f790d5d4`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e6-su6-sp1-instanton-elliptic-complex) | + | + | + + | + | + | + | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-II-paranoid.log) |
| E III | paranoid | [`f26c2329db`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/spin10-u1-instanton-elliptic-complex) | + | + | + + | + | + | − | 1 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-III-paranoid.log) |
| E IV | paranoid | [`6031d476b4`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-instanton-elliptic-complex) | + | + | + + | + | + | + | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-IV-paranoid.log) |
| E V | paranoid | [`b3a1db753c`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e7-su8-instanton-elliptic-complex) | + | + | + + | + | + | + | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-V-paranoid.log) |
| E VI | paranoid | [`c0d4f05737`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e7-spin12-sp1-instanton-elliptic-complex) | + | + | + + | + | + | − | 1 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-VI-paranoid.log) |
| E VII | paranoid | [`370c11165f`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e6-u1-instanton-elliptic-complex) | + | + | + + | + | + | + | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-VII-paranoid.log) |
| E VIII | paranoid | [`c14e2dacf4`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex) | · | + | − − | − | ... | · | 1 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-VIII-paranoid.log) |
| E IX | plain | [`75b3fa369a`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-e7-sp1-instanton-elliptic-complex) | + | · | + | · | · | · | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-IX-plain.log) |
| E IX | paranoid | [`75b3fa369a`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e8-e7-sp1-instanton-elliptic-complex) | · | + | + | ... | · | · | ? | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-IX-paranoid.log) |
| F I | plain | [`724742f1da`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex) | + | · | + | · | · | · | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/F-I-plain.log) |
| F I | paranoid | [`724742f1da`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex) | − | + | + + | − | − | − | 1 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/F-I-paranoid.log) |
| F II | paranoid | [`53633cd5fc`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/f4-spin9-instanton-obstruction) | + | + | + + | + | + | + | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/F-II-paranoid.log) |
| G | paranoid | [`58f04cb9a2`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/g2-so4-instanton-obstruction) | + | + | + + | + | + | + | 0 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/G-paranoid.log) |
| E VIII | plain | earlier, tree unknown | + | · | − | · | · | · | 1 | [log](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/receipts/E-VIII-plain.log) |

</details>

<!-- END frozen exceptional checker summary -->

E I’s paranoid log records a lean4lean timeout and stops during con-leche. E IX’s stops during lean4lean. E III and E VI record con-ron’s expression-arena capacity limit. E VIII’s packaged paranoid run records Lean paranoid acceptance, nanoda stack overflow and a lean4lean timeout, and stops during con-leche. Its earlier plain run records nanoda failure and Lean default acceptance before an unused declaration was removed from `Model.lean`. The earlier imported source digest is unavailable. The two E VIII runs share the same Challenge and Main roots.

A fresh Linux replay on the packaged E VIII workspace built the full solution and matched `E8So16InstantonComplex.main_theorem` against the frozen Challenge. **Lean default accepted the solution.** The operator stopped nanoda when the guest had 202 MiB of physical memory and 1,622 MiB of logical swap available. Nanoda produced no mathematical verdict. Its child status was 143, and the comparator exited 1 after 15,103.6 seconds. [Run record](../proof_evidence/replay_diagnostics/e8-so16-instanton-elliptic-complex/comparator-plain-resized.json) · [Raw transcript](../proof_evidence/replay_diagnostics/e8-so16-instanton-elliptic-complex/comparator-plain-resized.log)

F I’s entries refer to the frozen release. The changed helper and its verification are discussed in [PR #3](https://github.com/NousResearch/math-and-science/pull/3). Later source-bound comparisons have separate records in [PR #107](https://github.com/NousResearch/math-and-science/pull/107).

The `lean/` directory contains all twelve separate projects. To build E V with `elan` on Linux or WSL,
start in this directory:

```bash
cd lean/e7-su8-instanton-elliptic-complex
lake exe cache get
lake build
printf '%s\n' 'import Main' '#print axioms E7Su8InstantonComplex.main_theorem' | lake env lean --stdin
```

To check E V with all bundled checkers, run this in the same project directory with
`bubblewrap` available. The [archived E V paranoid transcript](receipts/E-V-paranoid.log) records acceptance by all six checker configurations.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid
```

From the paper directory, run the independent E V and G arithmetic checks with Python 3.9+,
or rebuild the LaTeX source with Tectonic:

```bash
python3 supplementary_checks.py
tectonic paper.tex
```
