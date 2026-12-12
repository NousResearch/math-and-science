# Cohomology of the BD I(2,q) exterior symbol

The [frozen theorem](lean/Challenge.lean) gives a lower bound in degree two. The following supplement computes every degree, including the exceptional complex fibers.

For $q\ge3$ and every nonzero real covector $\xi$, the sole nonzero cohomology group is in degree two, with

$$
  \dim_{\mathbb{R}} H^2(\xi)=\binom{q+1}{2}-2.
$$

Over $\mathbb{C}$, decompose the two row weights as $U_+=\operatorname{span}\{x_j+i y_j\}$ and $U_-=\operatorname{span}\{x_j-i y_j\}$.
The same dimensions hold for $\xi=u+v$ whenever $0\ne u\in U_+$ and $0\ne v\in U_-$.
On either pure-weight subspace, away from the origin, the degree-two dimension increases by $\binom{q-1}{2}$, and $\dim_{\mathbb{C}}H^k=\binom qk$ for $3\le k\le q$. The other groups vanish.

## Proof

Let $Q_k$ be the degree-$k$ component of the exterior algebra modulo the ideal of isotropy two-forms, and let $D_\xi$ act on this quotient by left exterior multiplication. Write $z_j=x_j+i y_j$ and $w_j=x_j-i y_j$, with juxtaposition denoting the exterior product.
The manuscript’s quadratic generator lemma gives the generators, up to nonzero constants, as $z_iw_j-z_jw_i$ and $\sum_j z_jw_j$.
Thus the pure degree-two pieces are $\Lambda^2U_+$ and $\Lambda^2U_-$, and the mixed piece is $\mathrm{Sym}^2\mathbb{C}^q/\mathbb{C} I_q$ after identifying the coordinate labels in the two weights.
In the quotient,

$$
z_i z_j w_k=z_i z_k w_j=-z_k z_i w_j=-z_k z_j w_i
=z_j z_k w_i=z_j z_i w_k=-z_i z_j w_k .
$$

This identity also applies to repeated indices. Exchanging the weights gives the other mixed cubics. Every higher mixed monomial contains a mixed cubic. All generators have both weights, so the quotient in degree $k\ge3$ is exactly $\Lambda^kU_+\oplus\Lambda^kU_-$.

Suppose $D_\xi(a+b)=0$, with $a\in U_+$ and $b\in U_-$. The pure components give $u a=0$ and $v b=0$.
If both $u,v$ are nonzero then $a=c u$, $b=d v$, and the mixed component is $(d-c)u v$.
For nonzero vectors $x,y\in\mathbb{C}^q$, the symmetric part of $xy^\mathsf T$ is nonzero because its quadratic polynomial is the product of two nonzero linear forms. Its rank is at most two, so it cannot be a nonzero scalar matrix when $q\ge3$.
Consequently $u v$ survives in the mixed quotient and $c=d$. If $v=0$, the same argument with $u b$ forces $b=0$, and $a=c u$. Exchanging weights gives the other pure case. In every case $\ker(D_\xi:Q_1\to Q_2)=\mathbb{C}\xi$.

Let $s$ count the nonzero weight components of $\xi$. The map out of $Q_2$ kills its mixed piece and has rank $s\binom{q-1}{2}$ on the pure pieces, by splitting each active weight space along its nonzero component. Since

$$
 \dim Q_2=2\binom q2+\binom{q+1}{2}-1,\qquad
 \operatorname{rank}(D_\xi:Q_1\to Q_2)=2q-1,
$$

the stated degree-two dimensions follow. In higher degrees each active weight has the exact exterior complex of wedge multiplication by a nonzero vector (contract against a dual vector pairing to one). Each inactive weight has zero differential, including the incoming map from degree two. Finally, complex conjugation exchanges $U_+$ and $U_-$, so a nonzero real covector has both components. Complexification preserves its real cohomology dimensions.

The [exact elimination script](verify_bdi_fibers.py) constructs the ideal from the two-form generators, then adjoins the exterior-multiplication columns to obtain each quotient rank. Run `python3 verify_bdi_fibers.py` with Python 3.10 or later. It checks real and complex fibers for $q=3,4,5$ and an excluded $q=2$ fiber where $H^1$ is nonzero.
