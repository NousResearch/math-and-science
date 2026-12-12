# A Catalan lower bound at real rank-one covectors of A III(p,q)

For integers $q\ge p\ge1$, let $K$ be the manuscript's unitary isotropy two-form space on $V=\mathbb C^{p\times q}_{\mathbb R}$. At **every real covector of complex matrix rank one**,

$$
\dim_{\mathbb R}H^p(K,\xi)\ \ge\ \binom{2p-2}{p-1}-\binom{2p-2}{p-3}
=\frac{1}{p+1}\binom{2p}{p}.
$$

An out-of-range binomial is zero. The first six bounds are $1,2,5,14,42,132$. The paper constructs two and five independent classes for $p=2,3$ and $q\ge3$. This argument includes $p=q=2$ and any number of rows. It gives a lower bound at rank one. The manuscript's Lean export addresses its original two cases. See the [original construction](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L558-L659).

## Cycles and evaluation

The real inner product identifies covectors with complex matrices. Unitary row and column changes act isometrically and conjugate the generating endomorphisms $Z\mapsto AZ-ZB$ to endomorphisms of the same type. Thus they preserve $K$ and its exterior ideal. Singular value decomposition and multiplication of the differential by a nonzero scalar reduce any rank-one covector to $\xi=x_0$, the real part of entry $(0,0)$.

Use the paper's first-column coordinates $x_i,y_i$, and put $n=p-1$, $H_i=x_i\wedge y_i$ and $L'=\sum_{i=1}^n H_i$ on $W=\mathbb C^n_{\mathbb R}$. The column generator $L=H_0+L'$ lies in $K$. For each $n$-form $\alpha$ on $W$ with $L'\wedge\alpha=0$, the pulled-back $p$-form $y_0\wedge\alpha$ is a cycle because $x_0\wedge y_0\wedge\alpha=L\wedge\alpha$ belongs to the ideal.

Every real Lagrangian $n$-plane in $W$ has a real orthonormal basis $u_1,\ldots,u_n$ which is Hermitian-orthonormal: the imaginary parts of its pairings vanish by isotropy. Put $u_0=i e_0$ in the extra complex row. Choose $p$ pairwise orthogonal real vectors $d_j\in\mathbb R^q$ each having first coordinate one. For example take $d_0$ with ones in the first $p$ entries and zeros elsewhere, and for $1\le j<p$ take $j$ ones followed by $-j$ and zeros. Put $X_j=u_j d_j^\top$ with the other left factors embedded in rows $1,\ldots,n$. Every $X_j$ is in $\ker x_0$. For $j\ne k$, both $X_jX_k^*$ and $X_k^*X_j$ vanish. Every generator of $K$ evaluates to zero on each such pair, by the trace formula in the [column-frame lemma](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L569-L599). Expanding exterior products shows that the whole degree-$p$ ideal vanishes on the frame, as does every boundary. For $p=1$ the degree-one ideal is zero. Evaluation of $y_0\wedge\alpha$ on this frame gives $\alpha(u_1,\ldots,u_n)$.

## Independent classes

Here is an elementary family of forms detected by those evaluations. Choose disjoint singleton slots among $1,\ldots,n$, with $x_i$ or $y_i$ in each. Pair the remaining $2m$ slots using a noncrossing perfect matching in their natural order. Form the exterior product of the chosen singletons and one factor $H_i-H_j$ for each matched pair $i<j$, using the slots in a fixed order. It is an $n$-form. Wedging with $L'$ kills it: each singleton kills its own $H_i$, and $(H_i+H_j)\wedge(H_i-H_j)=0$ on every pair.

These forms are linearly independent. Distinct singleton slots or choices have disjoint monomial support. Within a fixed singleton pattern, the leading monomial, ordering pair slots to prefer the earlier occupied slot, selects the left endpoint of every pair. For a noncrossing perfect matching the left endpoints uniquely determine the matching by the usual stack rule. Thus the leading monomials are distinct.

To see that their classes survive the quotient, take metric duals in $W$, writing $a_i,b_i$ for the real and imaginary coordinate vectors. On two slots the dual of a difference is

$$
a_i\wedge b_i-a_j\wedge b_j
=(a_i+a_j)\wedge(b_i-b_j)+a_i\wedge b_j-a_j\wedge b_i .
$$

Each term spans an isotropic plane in those slots. Wedging choices on disjoint slots with the singleton vectors gives decomposable Lagrangian volumes. Thus every linear combination $\alpha$ of the displayed forms has its metric dual in the span of these volumes. If the corresponding cohomology class vanished, the frame evaluations would make $\alpha$ vanish on every Lagrangian volume. Pairing with its own dual would give $\|\alpha\|^2=0$. This proves independence in cohomology, including the empty product when $p=1$.

For the count, fix a singleton pattern leaving $2m$ slots. The number of noncrossing matchings is $\binom{2m}{m}-\binom{2m}{m-1}$ by the reflection count for balanced parentheses. In this same pattern the dimensions of the exterior monomial spaces of degrees $n$ and $n-2$ are precisely those two binomials: choose $m$ or $m-1$ double slots. All other slots have occupancy zero. Summing the difference over singleton patterns gives $\binom{2n}{n}-\binom{2n}{n-2}$, as claimed.

## Arithmetic check

Run `python3 check_aiii_frames.py` in this directory. It constructs integer frames from graphs of symmetric matrices, checks their Hermitian and right-factor orthogonality, and checks the column-generator cycle identity for their volume forms. It measures a rank modulo 1009, which gives a lower bound on the rational rank of the same integer matrix. The frames reach $1,2,5,14,42,132$ for $p=1,\ldots,6$. The proof above treats all $q\ge p$.
