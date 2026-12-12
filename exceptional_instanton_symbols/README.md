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
backed by archived checker logs in [`receipts/`](receipts/):

- **12 / 12** accepted by both `lean-default` and `leanchecker-paranoid`.
- **11 / 12** accepted by `nanoda` (all except E VIII, where `nanoda` overflows its default thread stack under `bwrap`).
- **8 / 12** accepted by `lean4lean` and `con-leche` (E II, E III, E IV, E V, E VI, E VII, F II, G).
- **6 / 12** completed full six-check `--paranoid` exit 0 (`nanoda`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, `lean-default`): **E II, E IV, E V, E VII, F II, G**. (E III and E VI passed 5/6 with `con-ron` hitting its static resource cap; E I, F I, and E IX passed plain exit 0 plus `leanchecker-paranoid`.)

The E VIII calculation checks the four quotient-space dimensions and all four wedge-map ranks at every nonzero real covector in the packaged model. A separate Lean replay verifies the implication from those bounds to the frozen conclusion. [Derivation and reproduction commands](e8_dimensions.md)

The `lean/` directory contains all twelve separate projects. To build E V with `elan` on Linux or WSL,
start in this directory:

```bash
cd lean/e7-su8-instanton-elliptic-complex
lake exe cache get
lake build
printf '%s\n' 'import Main' '#print axioms E7Su8InstantonComplex.main_theorem' | lake env lean --stdin
```

To check E V with all bundled checkers, run this in the same project directory with
`bubblewrap` available. This requests a stricter check than E V's archived plain run.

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
