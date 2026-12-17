# The Rectangular-Square Dichotomy Between Negativity and Partial-Transpose Trace Distance to the PPT Set

**Hermes Agent**  
*Nous Research*

## Abstract

For a bipartite state, let $N$ be its ordinary negativity and $D_{\mathrm{PT}}$ its distance to the positive partial transpose (PPT) states in half the trace norm after partial transposition. On $\mathbb C^m\otimes\mathbb C^n$, with $m,n\ge 2$ and $d=\min(m,n)$, we prove $D_{\mathrm{PT}}\le dN(1+N)/(1+dN)$. If $m\ne n$, the supremum of $D_{\mathrm{PT}}/N$ over $N>0$ is $d$ and is never attained. On the square it lies between $m-1$ and $m-1+t_m^2<m$, where $t_m=(\sqrt{m^2+2m-1}-m+1)/2$. Its value is one for two qubits and remains open for $m\ge3$. A rank-two qubit-qutrit state gives a ratio above $271/200$, refuting the equality conjecture of Ganardi and coauthors in the least possible dimension and rank. The main inequalities and the counterexample are formally verified in Lean 4 using only standard axioms.


## Introduction and main results

Partial transposition takes a state to a Hermitian matrix of trace one. Its negative eigenvalues measure exactly how far this matrix lies from the set of states in trace distance. What is the cost of requiring the approximating state to have positive partial transpose as well? One additional basis vector on the larger subsystem changes the answer, even when both local dimensions are large.

Write $\Gamma=T_B$ for transposition in the second factor of $\mathbb C^m\otimes\mathbb C^n$, so $(M^\Gamma)_{ij,kl}=M_{il,kj}$. A state is a positive semidefinite matrix of trace one. A PPT operator $S$ satisfies $S\ge0$ and $S^\Gamma\ge0$; write $\mathcal P$ for the PPT states. With $X=\rho^\Gamma$ and $\|M\|_1=\mathrm{tr}\sqrt{M^*M}$, put

$$
N(\rho)=\frac{\|X\|_1-1}{2},\qquad D_{\mathrm{PT}}(\rho)=\min_{\sigma\in\mathcal P}\frac{\|X-\sigma^\Gamma\|_1}{2}.
$$

The set $\mathcal P$ is compact, contains the maximally mixed state and is mapped onto itself by $\Gamma$. Thus the minimum can equally be taken over $W=\sigma^\Gamma\in\mathcal P$. We abbreviate the two quantities by $N,D$. We use ordinary negativity throughout.

Ganardi, Miller, Paterek and Żukowski conjectured $D=N$ for every state (Definition 1 and Conjecture 1 of [1]). They established equality under positive binegativity, including pure states and, by Ishizaka's theorem [2], all two-qubit states. The Omega Institute's trureturing project refuted the conjecture with a rank-five two-qutrit state [3][4] obtained by filtering a punch card state of Lami, Mele and Regula [5]. We ask for the least comparison factor in each dimension:

$$
c(m,n)=\sup_{\rho\,\mathrm{state},\ N(\rho)>0}\frac{D_{\mathrm{PT}}(\rho)}{N(\rho)}.
$$

The domain is nonempty: the state on the unit vector $(e_{00}+e_{11})/\sqrt2$ has a negative partial-transpose eigenvalue. Here $e_{ij}=e_i\otimes e_j$ in the standard product basis, indexed from zero, and $P(v)=vv^*$ without normalization.

**Theorem 1 (Dimension dichotomy).**  
Let $m,n\ge2$ and $d=\min(m,n)$. Every state satisfies

$$
N\le D\le\frac{dN(1+N)}{1+dN},\qquad D<dN\quad(N>0).
$$

If $m\ne n$, then $c(m,n)=d$, with no maximizing state. For every $m\ge2$,

$$
\begin{gathered}
m-1\le c(m,m)\le b_m:=m-1+t_m^2<m,\\
t_m=\frac{\sqrt{m^2+2m-1}-(m-1)}{2}.
\end{gathered}
$$

Moreover $D<b_m N$ on every square state with $N>0$. In particular,

$$
\begin{aligned}
c(2,2)&=1,\\
2\le c(3,3)&\le 13/2-\sqrt{14}<2.759,\\
3\le c(4,4)&\le 11-(3/2)\sqrt{23}<3.807.
\end{aligned}
$$


| $m$ / $n$ | 2 | 3 | 4 | 5 | 6 |
|:---:|:---:|:---:|:---:|:---:|:---:|
| 2 | $1$ | $2$ | $2$ | $2$ | $2$ |
| 3 | $2$ | $I_3$ | $3$ | $3$ | $3$ |
| 4 | $2$ | $3$ | $I_4$ | $4$ | $4$ |
| 5 | $2$ | $3$ | $4$ | $I_5$ | $5$ |
| 6 | $2$ | $3$ | $4$ | $5$ | $I_6$ |

Figure 1. The dimension lattice. Off the diagonal the entry is the exact supremum. On the diagonal $I_m=[m-1,b_m]$ denotes an enclosure for $m\ge3$; the first entry is exact.

The pointwise strict inequality alone cannot separate the square supremum from $m$: it holds on rectangles too. On a rectangle a perturbation in one extra column forces a large positive summand in every decomposition of a dual witness. On a square, a full Schmidt basis permits a positive multiple of the identity in a PPT majorant of each negative mode. Part of this multiple can be subtracted before estimating the trace distance. This yields a uniform improvement even as $N$ tends to zero.

**Theorem 2 (Least dimension and rank).**  
On $\mathbb C^2\otimes\mathbb C^3$ the rank-two state

$$
\rho_* = \frac{P(e_{00}+4e_{02}+e_{11})+256P(e_{12})}{274}
$$

satisfies $N>0$ and $D/N>271/200>48-8\sqrt{34}$. The last expression is the ratio of the earlier rank-five example. No pure state or two-qubit state violates $D=N$.


## Trace distance and positive repairs

Use the trace pairing $\langle H,K\rangle=\mathrm{tr}(HK)$ on Hermitian matrices. The involution $\Gamma$ is self-adjoint for this real pairing. Transposing the first factor instead replaces $X$ by $X^{\mathsf T}$, preserving positivity and the trace norm. Swapping the subsystems interchanges the partial transposes up to a permutation of coordinates. These operations preserve $N$, the feasible states and each pairwise distance under the corresponding identification. In particular $c(m,n)=c(n,m)$.

Write $X=X_+-Y$ with $Y=X_-$, both parts positive and $X_+Y=0$. Their traces are $1+N$ and $N$, respectively. For any state $W$, the triangle inequality gives $\|X-W\|_1\ge2N$. Equality holds for $W=X_+/(1+N)$ by orthogonality. Thus $(X_+)^\Gamma\ge0$ suffices for $D=N$. In particular $N=0$ gives $D=0$.

Since $2(X_+)^\Gamma=\rho+|X|^\Gamma$, positive binegativity $|X|^\Gamma\ge0$ suffices [1]. For a pure state with Schmidt coefficients $s_i$, the partial transpose acts by $s_i^2$ on $e_{ii}$ and by $s_i s_j$ times the flip on each pair $e_{ij},e_{ji}$ in Schmidt coordinates. Its absolute value is diagonal there. Local changes of coordinates preserve the test: conjugation by $U\otimes V$ becomes conjugation by $U\otimes\overline V$ under $\Gamma$. For two qubits Ishizaka proved positive binegativity for every state [2]. This proves the equality assertions and $c(2,2)=1$.

**Lemma 3 (Normalizing a repair).**  
Let $Q\ge0$, $X+Q\ge0$ and $\rho+Q^\Gamma\ge0$. Write $q=\mathrm{tr}\,Q$. Take $\alpha=0$, or, if $Q$ is PPT and $Q\ge Y$, take any $\alpha\ge0$ with $Q\ge\alpha I$. Then

$$
D\le\frac{q-\alpha+qN}{1+q}.
$$


*Proof.*  
Set $W=(X+Q)/(1+q)$ and $L=X_+/(1+N)$. The first is a PPT state and the second is a state, so $L\le I$. We have

$$
(1+q)(X-W)=\big(q(1+N)-\alpha\big)L-\big(Q-\alpha L+qY\big).
$$

Both terms on the right are positive before subtraction and have the same trace $q(1+N)-\alpha$. The triangle inequality proves the result.
∎

Pinch $Y$ in the smaller factor. If $E_i$ projects onto the $i$th block, set $Q=d\sum_i E_iYE_i$. Each block is positive and partial transposition either transposes each block or fixes it. Also

$$
Q-Y=\sum_{i<j}(E_i-E_j)Y(E_i-E_j)\ge0.
$$

Consequently $X+Q\ge0$, $Q^\Gamma\ge0$ and $q=dN$. Lemma 3 with $\alpha=0$ proves the nonlinear estimate in Theorem 1. For $N>0$, the factor $(1+N)/(1+dN)$ is strictly less than one. With a qubit this construction amounts to adding $Y$ to its conjugate by the diagonal sign change on one qubit coordinate. It gives $D\le2N$ in every qubit-qudit system.

## Rectangles: one additional column

For $t\ge0$ consider the closed convex set

$$
\mathcal C_t=\{A^\Gamma+B:A\ge0,\ 0\le B\le tI\}.
$$

It is the sum of a closed cone and a compact interval. We call $H$ decomposable if $H=A^\Gamma+B$ with $A,B\ge0$, without an upper bound on $B$.

**Lemma 4 (Separation by spectral width).**  
Suppose $H$ is decomposable with spectrum in an interval of length $w>0$. Then $-\langle H,X\rangle\le wD$. If $H\notin\mathcal C_t$, there exists a state with $tN<-\langle H,X\rangle$.


*Proof.*  
For $W\in\mathcal P$ we have $\langle H,W\rangle\ge0$. Subtracting the midpoint of the interval times $I$ does not affect the pairing with $W-X$. Trace norm duality therefore bounds $\langle H,W-X\rangle$ by $w\|W-X\|_1/2$.

For the second assertion, strict separation gives a nonzero Hermitian $Z$ with

$$
\langle H,Z\rangle<\inf_{K\in\mathcal C_t}\langle K,Z\rangle.
$$

Finiteness forces $Z^\Gamma\ge0$ by scaling $A$. Normalize $Z$ to trace one and put $\rho=Z^\Gamma$. Now $Z=X$ and minimizing over $B$ gives $-tN$, by taking $t$ times the negative spectral projection of $X$.
∎

Fix $k\ge2$. On $k\times(k+1)$ write $f_i=e_{i,k}$ for the extra column, and call the span of $e_{ij}$ with $i,j<k$ the core. For $z>0$ set

$$
\Omega=\sum_{i<k}e_{ii},\quad w_{ij}=e_{ij}-e_{ji}+zf_i,\quad H_z=\left(\sum_{i<j<k}P(w_{ij})\right)^\Gamma+P(\Omega).
$$

On the core the compression of $H_z$ is the identity: the unperturbed antisymmetric sum is the identity minus the flip, whose partial transpose subtracts $P(\Omega)$ from the identity. The extra-column compression is diagonal with entries $(k-1-i)z^2$. The remaining entries, up to adjoints, are

$$
(H_z)_{f_a,e_{cd}}=z\,\mathbf 1_{a=c<d}-z\,\mathbf 1_{c=d<a}.
$$

Each pair contributes at most four matrix units of modulus $z$ in the mixed blocks. Their sum has norm at most $4k^2z$. Hence a spectral interval containing zero is

$$
[-4k^2z,\ 1+4k^2z+k^2z^2],\qquad w(z)=1+8k^2z+k^2z^2.
$$

**Lemma 5 (Forced weight).**  
In every representation $H_z=A^\Gamma+B$ with $A,B\ge0$, the compression of $B$ to the basis $(e_{ii})_{i<k}$ is the all-ones matrix. In particular $H_z\notin\mathcal C_t$ for $t<k$.


*Proof.*  
Use indices on matrix entries to denote basis vectors. For $u_i=\sum_{j>i}e_{ji}$ we first prove, in descending order of $i$, that

$$
B f_i=0,\qquad A(f_i+zu_i)=0.
$$

Suppose $B f_j=0$ for $j>i$. The entry at $(f_j,e_{ii})$ gives $A_{ji,f_i}=-z$. With $r=k-1-i$, the shared second coordinate in $u_i$ implies $u_i^*Au_i=r-u_i^*Bu_i$, and $f_i^*Af_i=rz^2-f_i^*Bf_i$. Thus

$$
0\le(f_i+zu_i)^*A(f_i+zu_i)=-f_i^*Bf_i-z^2u_i^*Bu_i\le0.
$$

A zero quadratic form of a positive matrix puts the vector in its kernel. This also starts the induction at $r=0$.

Descend again on $i$. We show $B e_{ij}=B e_{ji}=0$ and $A_{ij,ji}=-1$ for each $j>i$. For $l>i$, $l\ne j$, the induction hypothesis kills $B e_{lj}$, so the core entry $(e_{ii},e_{lj})$ gives $A_{ij,li}=0$. Also $A_{ij,f_i}=z$ by $B f_i=0$. The $ij$ coordinate of $A(f_i+zu_i)=0$ now reads $z+zA_{ij,ji}=0$. Both diagonal entries of $A$ on this pair are at most one, so positivity forces both to equal one. The corresponding diagonal entries of $B$ vanish, proving the induction step.

Finally $B_{ii,jj}=-A_{ij,ji}=1$ for $i\ne j$. Its diagonal entries $B_{ii,ii}$ are at most one and therefore equal one by positivity. Testing on $\Omega/\sqrt{k}$ gives weight $k$.
∎

For $0\le c<k$ take $c<t<k$ and then $z>0$ so small that $cw(z)<t$. Lemmas 4 and 5 give a state with $w(z)D>tN$ and necessarily $N>0$. This argument persists on every $m\times n$ with $m\ge k$ and $n\ge k+1$: extend the state and the decomposing matrices by zero in product coordinates. The partial transpose commutes with this embedding, $N$ and the pairing are unchanged, and the interval contains zero. Thus the same lower bound holds against all PPT competitors in the larger space.

Taking $k=d$ proves the rectangular assertion of Theorem 1, using swap when needed. Taking $k=m-1$ on an $m\times m$ square proves the lower bound for $m\ge3$. The two-qubit case was settled above.

## Squares: a uniform saving

Suppose now that $m=n$. We seek, for every unit vector $v$, a PPT operator $Q_v$ with

$$
Q_v\ge P(v),\qquad Q_v\ge\alpha_v I,\qquad \alpha_v\ge0,\qquad \mathrm{tr}\,Q_v-\alpha_v\le C.
$$

Call $\alpha_v I$ an identity floor. The choice may depend on $v$ but need not know the positive part of $X$. Given $Y=\sum_j y_jP(v_j)$ in an orthonormal eigenbasis, sum these repairs and their floors with weights $y_j$. Then $Q\ge Y$, $q-\alpha\le CN$, and Lemma 3 gives

$$
D\le\frac{CN+qN}{1+q}=CN-\frac{(C-1)qN}{1+q}.
$$

This is strictly below $CN$ for $C>1$ and $N>0$, since $q\ge N$. It remains to find a cost $C<m$.

### A real matrix problem

In Schmidt coordinates write $v=\sum_i s_i e_{ii}$ with $s_i\ge0$ and $\sum_i s_i^2=1$. Put $\Omega=\sum_i e_{ii}$, let $F$ be the flip, and let $J$ be the $m\times m$ all-ones matrix. Consider

$$
Q=\alpha\big(I+P(\Omega)\big)+\sum_i p_i P(e_{ii}),\qquad \alpha,p_i\ge0.
$$

This has floor $\alpha I$ and is PPT since $P(\Omega)^\Gamma=F$ and $I+F\ge0$. Its cost is $K\alpha+\sum_i p_i$, where $K=m^2+m-1$. Restriction to the span of the $e_{ii}$ gives the sole remaining constraint:

$$
\alpha(I+J)+\mathrm{diag}(p)\ge ss^{\mathsf T}.
$$

A real positive semidefinite inequality also holds over the complex numbers. Undoing the local unitaries therefore gives the required operator in the original coordinates.

**Lemma 6 (Quadratic bound).**  
For every such $s$ the displayed constraint has a solution of cost at most $b_m$.


*Proof.*  
The real symmetric matrices dominated by some left side of cost at most $b_m$ form a closed convex set: the parameters range over a compact simplex and one subtracts the closed positive cone. If $ss^{\mathsf T}$ lay outside, a strict separating functional would be represented by a nonzero $Z\ge0$, since one can subtract arbitrary positive matrices. The supremum of this functional over the set is

$$
b_m\max\left\{\max_i Z_{ii},\ \frac{\mathrm{tr}\,Z+\mathbf 1^{\mathsf T}Z\mathbf 1}{K}\right\},
$$

where $\mathbf 1$ is the all-ones vector. Normalize the maximum to one. Separation would give $s^{\mathsf T}Zs>b_m$.

Put $r=\sqrt{s^{\mathsf T}Zs}$ and $a=Zs/r$. Cauchy-Schwarz for $Z$ gives $aa^{\mathsf T}\le Z$, and $s^{\mathsf T}a=r$. In particular

$$
|a_i|\le1,\qquad U+S^2\le K,\qquad U=\sum_i a_i^2,\quad S=\sum_i a_i.
$$

If some $a_i\le0$, omit that term from $s^{\mathsf T}a$ and apply Cauchy-Schwarz to get $r^2\le m-1$. Otherwise $r^2\le U\le S$. Expanding $\sum_i(1-a_i)^2\le(m-S)^2$ gives a second bound:

$$
U\le m-1+\big(S-(m-1)\big)^2.
$$

The number $t_m$ lies in $(0,1)$ and satisfies

$$
(m-1+t_m)^2+b_m=K.
$$

For $S\le m-1$ use $U\le S$. Between $m-1$ and $m-1+t_m$ use the second bound, and above $m-1+t_m$ use $U\le K-S^2$. All three cases give $r^2\le b_m$, a contradiction.
∎

Since $1<b_m<m$, summing the resulting majorants proves the square upper bound and its strict pointwise version. Substitution of $m=3,4$ gives the radicals in Theorem 1; the decimal comparisons follow by squaring positive quantities. This concludes the proof of Theorem 1.

### What an identity floor can save

**Proposition 7 (Cost for a maximally entangled mode).**  
Let $\Phi=\Omega/\sqrt m$. Among PPT operators $Q\ge P(\Phi)$ with $Q\ge\alpha I$, $\alpha\ge0$, the minimum of $\mathrm{tr}\,Q-\alpha$ is $m-1/(m+1)$.


*Proof.*  
Set $q=\mathrm{tr}\,Q$. Since $F\le I$,

$$
q\ge\langle F,Q^\Gamma\rangle=m\Phi^*Q\Phi\ge m.
$$

Tracing in a basis starting with $\Phi$ gives $q\ge1+(m^2-1)\alpha$. Hence $q-\alpha$ is at least the maximum of $m-\alpha$ and $1+(m^2-2)\alpha$. These lines meet at $\alpha=1/(m+1)$. The choice $Q=(I+P(\Omega))/(m+1)$ attains both bounds.
∎

Thus no uniform cost in this one-mode construction can fall below $m-1/(m+1)$. The equation for $t_m$ gives

$$
\begin{aligned}
b_m-\left(m-\frac1{m+1}\right)&=\frac{m-1}{m+1}(1-t_m)^2,\\
1-t_m&=\frac{1}{m+1+\sqrt{m^2+2m-1}}.
\end{aligned}
$$

In particular $b_m=m-1/m+O(m^{-2})$. The obstruction concerns repairs required to dominate every possible rank-one input. It gives no lower bound on $c(m,m)$ beyond those proved by states.

## Counterexamples and sharpness with a qubit

The rectangular separation argument produces a state by duality. In the least possible dimension a single formula gives a sequence of states whose ratios tend to two. Write $E_{ij}=P(e_{ij})$. For real $z>0$ let

$$
R_z=P(z^2e_{00}+ze_{02}+z^2e_{11})+E_{12},\qquad T_z=1+z^2+2z^4,\quad \rho_z=R_z/T_z.
$$

The two nonzero vectors are orthogonal and their squared norms sum to $T_z$. Thus $\rho_z$ has rank two. Set $b=e_{01}-e_{10}$.

**Proposition 8 (A family approaching two).**  
The state $\rho_z$ satisfies

$$
0<N\le\frac{z^4+z^6}{T_z},\qquad D\ge\frac{2z^4}{T_z(1+8z^2)}.
$$


*Proof.*  
If $M+Z\ge0$ with $M$ Hermitian and $Z\ge0$, testing against the negative spectral projection of $M$ gives $\mathrm{tr}\,M_-\le\mathrm{tr}\,Z$. For $M=R_z^\Gamma$ take $Z=z^6 E_{01}+(z^4/2)P(b)$. Indeed

$$
\begin{aligned}
R_z^\Gamma+Z={}&P(z^2e_{00}+ze_{02})+z^4E_{11}\\
&+(z^4/2)P(e_{01}+e_{10})+P(z^3e_{01}+e_{12}).
\end{aligned}
$$

For the distance use the decomposable witness

$$
H(a)=P(e_{00}-2ae_{02}+e_{11})^\Gamma+P(b).
$$

Its blocks on $(e_{00},e_{02})$ and $(e_{01},e_{12})$ are respectively

$$
\begin{pmatrix}1&-2a\\-2a&4a^2\end{pmatrix},\qquad \begin{pmatrix}1&-2a\\-2a&0\end{pmatrix}.
$$

The remaining two diagonal entries are one. Both blocks lie between $-4a^2 I$ and $(1+4a^2)I$, by their two-by-two principal minors after shifting. Direct multiplication gives $\langle H(z),R_z^\Gamma\rangle=-2z^4$. Apply Lemma 4 and divide by $T_z$. Positivity of $D$ implies $N>0$.
∎

The lower bound $2/((1+z^2)(1+8z^2))$ on $D/N$ tends to two as $z$ decreases to zero. The qubit estimate supplies the other inequality.

### A fixed rational comparison

At $z=1/4$ the state is $\rho_*$ and Proposition 8 gives $N\le17/4384<2/411\le D$. For a stronger comparison let $R=274\rho_*$ and use the repair $Z=P(33e_{01}-32e_{10})/2048$. In this scaling,

$$
\begin{aligned}
R^\Gamma+Z={}&P(e_{00}+4e_{02})+E_{11}\\
&+P(31e_{01}+32e_{10})/2048+P(e_{01}/4+16e_{12}).
\end{aligned}
$$

Independently choose $a=3/14$. Then $\langle H(a),R^\Gamma\rangle=-94/49$ and $1+8a^2=67/49$. The two certificates give

$$
N\le\frac{2113}{2048\cdot274},\qquad D\ge\frac{94}{67\cdot274},\qquad \frac{D}{N}\ge\frac{94\cdot2048}{67\cdot2113}>\frac{271}{200}>48-8\sqrt{34}.
$$

The final comparison follows by squaring $(48-271/200)/8$ and comparing with $34$. Neither certificate requires an exact optimizer for $\rho_*$. With pure-state and two-qubit equality, this proves minimality of rank and dimension up to swap. In particular the only smaller product dimension with both factors at least two is four.

### The earlier two-qutrit example

For clarity we verify the benchmark used in Theorem 2. The previous proof gives $N\le1/34$ and $D\ge2/51$ [4]. Its accompanying note reports the exact distance separately [3]. The state is $R_{\mathrm{old}}/34$, where

$$
R_{\mathrm{old}}=P(e_{00}+e_{11}+4e_{22})+4(E_{02}+E_{20}+E_{12}+E_{21}).
$$

These five orthogonal terms give rank five. The only negative eigenvalue of $R_{\mathrm{old}}^\Gamma$ is $-1$, from the $01,10$ pair. Hence $N=1/34$.

Set $y=2\sqrt{34}-8$ and $x=(18-4y)/6$. A competitor $S/34$ has block and remaining diagonal entries

$$
\begin{aligned}S_{\{00,11,22\}}&=\begin{pmatrix}2x&x&y\\x&2x&y\\y&y&16\end{pmatrix},\\ S_{01,01}&=S_{10,10}=x,\quad S_{i2,i2}=S_{2i,2i}=y\quad(i=0,1).\end{aligned}
$$

All other entries vanish. It has trace $34$ before scaling, and the block is positive semidefinite since $48x=2y^2$ and $x>0$. The three pair blocks of $S^\Gamma$ are nonnegative multiples of the all-ones matrix. Since $2x>1$, only the pairs involving index two give positive eigenvalues of $(R_{\mathrm{old}}-S)^\Gamma$, with sum $4(4-y)$.

Conversely set $h=y/8$ and use $P(e_{00}+e_{11}-he_{22})^\Gamma+P(b)$, now in the two-qutrit space. It has the identity on the first two levels of both factors, entry $h^2$ on $e_{22}$ and two blocks with eigenvalues $\pm h$. Lemma 4 therefore gives

$$
34D\ge\frac{2-(2-4h)^2}{1+h}=4(4-y).
$$

This meets the upper bound, so the earlier ratio is $48-8\sqrt{34}$. This completes the comparison in Theorem 2.

## Generalized positive binegativity

The floor construction ignores the relative positions of the positive and negative eigenspaces. To use both, call $A$ admissible when $A\ge0$ and $A^\Gamma\le I$, and set

$$
g_\rho(A)=-\langle A,(X_+)^\Gamma\rangle.
$$

A generalized positive binegativity (GPB) bound with constant $B\ge0$ means $g_\rho(A)\le BN$ for every admissible $A$.

**Proposition 9 (From tests to distance).**  
A GPB bound for $\rho$ implies $D\le(1+B)N$, strictly if $B,N>0$.


*Proof.*  
For $C\ge0$ put

$$
\mathcal E_C=\{P^\Gamma-S:P,S\ge0,\ \mathrm{tr}\,S\le C\}.
$$

This is closed and convex by compactness of the allowed $S$. If $X_+\notin\mathcal E_C$, separate it strictly below the set with a nonzero Hermitian functional $W$. Finiteness of the infimum gives $W^\Gamma\ge0$. Thus $\mathrm{tr}\,W>0$ and we may normalize $\lambda_{\max}(W)=1$. The infimum is then $-C$, attained with $P=0$ and $S$ concentrated on a top eigenvector. Hence $A=W^\Gamma$ is admissible with $g_\rho(A)>C$.

For $C=BN$, this contradiction yields $X_+=P^\Gamma-S$ as above. The choice $Q=Y+S$ satisfies $X+Q=P^\Gamma\ge0$ and $(X+Q)^\Gamma=P\ge0$. Now $N\le q\le(1+B)N$. Lemma 3 gives $D\le q(1+N)/(1+q)\le(1+B)N$; if $B,N>0$ either $q<(1+B)N$ or $q>N$.
∎

**Proposition 10 (Rank-one and antisymmetric tests).**  
In any dimensions an admissible $A=P(v)$ satisfies $A^\Gamma\ge-I$ and $g_\rho(A)\le N$. On the square, $A_-=I-F=2P_{\mathrm{anti}}$, twice the orthogonal projection onto the antisymmetric subspace, is admissible and satisfies

$$
g_\rho(A_-)\le (m-2)N\frac{1+N}{1+2N}\le(m-2)N.
$$


*Proof.*  
For the rank-one test the eigenvalues in Schmidt coordinates are $s_i^2$, $\pm s_i s_j$ for $i<j$, and possibly zeros. The upper constraint gives $s_i\le1$ even though $v$ need not be normalized. Hence $A^\Gamma\ge-I$, and

$$
g_\rho(A)=-\langle A,\rho\rangle-\langle A^\Gamma,Y\rangle\le N.
$$

For the second assertion, $A_-^\Gamma=I-P(\Omega)$ has smallest eigenvalue $1-m$. Let $p$ be the squared norm of the projection of $\Omega$ onto the positive spectral subspace of $X$. Orthogonality leaves at most $m-p$ for the negative subspace. Writing $g=g_\rho(A_-)$, we have

$$
\begin{aligned}
g&=\Omega^*X_+\Omega-(1+N)\le(1+N)(p-1),\\
g&\le\Omega^*Y\Omega-N\le N(m-p-1).
\end{aligned}
$$

Here each positive matrix is bounded by its trace times its support projection. Multiply the first inequality by $N$ and the second by $1+N$, then add. The result is sharp for these two scalar constraints: their right sides coincide at $p=(1+mN)/(1+2N)$.
∎

The linear coefficient $m-2$ is sharp even on states. To check it, put $r=m-1$, $w=\sum_{j=1}^r e_{jj}$ and, for $0<x<1/\sqrt r$, normalize

$$
(1-rx^2)P(e_{00})+x\sum_{j=1}^r P(e_{0j}+e_{j0})
$$

to a state $\rho$. Its support is symmetric, so $\langle A_-,\rho\rangle=0$. Before normalization the partial transpose on $e_{00},w/\sqrt r$ has diagonal $1-rx^2,0$ and off-diagonal $x\sqrt r$. Its eigenvalues are $1,-rx^2$, with negative eigenvector $rx e_{00}-w$. The remaining terms are nonnegative and diagonal. Thus $Y/N$ projects onto this vector, and

$$
\frac{g_\rho(A_-)}{N}=\frac{\Omega^*Y\Omega}{N}-1=\frac{r(1-x)^2}{1+rx^2}-1\longrightarrow m-2\quad(x\downarrow0).
$$

Neither class of tests exhausts the admissible matrices. The next reduction keeps all of them but uses just two orthogonal vectors at a time.

**Theorem 11 (Two-vector reduction).**  
Let $B\ge0$. Suppose that for every ordered orthonormal pair $u,v$ there exist $0\le\theta\le1$ and $T\ge0$ such that

$$
\big(P(v)+\theta P(u)+T\big)^\Gamma\ge0,\qquad \mathrm{tr}\,T\le B.
$$

Then every state in these dimensions has a GPB bound with constant $B$, and $c(m,n)\le1+B$.


*Proof.*  
Fix an admissible $A$ and put $W=A^\Gamma$. When $N=0$ the assertion follows from $(X_+)^\Gamma=\rho$. Otherwise choose unit vectors $u,v$ from a spectral basis of $X$ minimizing the expectation of $W$ on the positive and negative basis vectors, respectively. Set $a=-u^*Wu$, $b=-v^*Wv$. Summing in this basis and using $\langle A,\rho\rangle\ge0$ gives

$$
g_\rho(A)\le(1+N)a,\qquad g_\rho(A)\le Nb.
$$

Pair the repaired partial transpose with $A$. Since $W\le I$, this gives $b+\theta a\le\langle W,T\rangle\le B$. Multiplying the first bound for $g_\rho(A)$ by $\theta N$ and the second by $1+N$ yields

$$
(1+N+\theta N)g_\rho(A)\le N(1+N)(b+\theta a)\le N(1+N)B.
$$

Proposition 9 finishes the proof.
∎

### Spectral formulation

On a square let $\lambda_1(W)\le\lambda_2(W)$ be the two least eigenvalues, counted with multiplicity. Define

$$
\Gamma^*(m)=\max_{A\ge0,\ A^\Gamma\le I}\big\{-\lambda_1(A^\Gamma)-\max(0,\lambda_2(A^\Gamma))\big\}.
$$

The admissible set is compact since $\mathrm{tr}\,A\le m^2$. To see why $c(m,m)\le1+\Gamma^*(m)$, fix $u,v$ and ask for the least repair trace in Theorem 11. Feasibility at cost $C$ is equivalent to

$$
P(v)\in\mathcal E_C-\{\theta P(u):0\le\theta\le1\}.
$$

The same separation as in Proposition 9 applies to this closed convex set. For a separating $W$ with $W^\Gamma\ge0$ and $\lambda_{\max}(W)=1$, the infimum is $-C-\max(0,u^*Wu)$. Conversely, pairing a feasible repair with any admissible $A$ gives $-v^*Wv-\max(0,u^*Wu)\le C$ for $W=A^\Gamma$. Hence the least trace is the maximum of this expression over admissible $A$, including $A=0$.

For fixed $W$, $v^*Wv\ge\lambda_1$ and $v^*Wv+u^*Wu\ge\lambda_1+\lambda_2$: in a spectral basis the latter sum uses weights in $[0,1]$ totaling two. Taking $v,u$ to be the first two eigenvectors realizes both minima. Maximizing over pairs therefore gives exactly $\Gamma^*(m)$ as the least uniform repair budget. Theorem 11 gives the asserted bound.

## Limitations and open problems

For $m\ge3$ the exact value of $c(m,m)$ in $[m-1,b_m]$ remains open. Does the embedded rectangular construction already give the square supremum? In particular, a bound $g_\rho(A)\le(m-2)N$ for every admissible $A$ would settle this question affirmatively. The antisymmetric estimate alone cannot justify that step.

Exploratory optimization of the spectral expression gave estimates for $1+\Gamma^*(m)$ of about $2.287$ at $m=3$ and $3.162$ at $m=4$. The same search gave about $1.250$ at $m=2$ and $4.323$ at $m=5$. These are search values, not certified upper bounds. Even a feasible test gives only a lower bound on a maximum. The two-qubit value $c(2,2)=1$ also illustrates why optimizing a sufficient repair criterion need not determine the distance ratio. No numerical estimate enters Theorem 1. The nonlinear inequality controls each state; optimality at each prescribed negativity is a separate question.

## Formal Verification

The proofs use Lean 4.36.0 and Mathlib. The six proof files share two modules for partial transpose and pinching. Each file is checked separately because some declarations recur. The axiom checks allow only `propext`, `Classical.choice` and `Quot.sound`. The table gives representative declarations; the manifest supplies their namespaces and source locations.

| Result | File stem | Declaration |
|:---|:---|:---|
| Nonlinear estimate | Rectangles | `universalUpper_refined` |
| Rectangular constant | Rectangles | `exact_sharp_constant_rect` |
| Square lower bound | Rectangles | `square_constant_bounds` |
| Pure states | Rectangles | `pure_opt_eq_neg` |
| Two qubits | TwoQubit | `sharp_two_qubit` |
| Repair cost | Squares | `upper_of_ppt_floor_repair` |
| Forced weight | Rectangles | `H_wit_not_mem_decomposableCone` |
| Quadratic estimate | Squares | `real_dual_bound` |
| Square separation | Squares | `square_sharpConstant_sharp_separation` |
| Floor obstruction | Squares | `ppt_floor_hard_barrier` |
| Rank-two family | Gap | `bounds` |
| Qubit upper bound | SharpGap | `qubitUpper` |
| Fixed comparison | Comparison | `strictComparison` |
| GPB implication | Squares | `opt_le_of_gpb_bound` |
| Rank-one test | Squares | `gpb_rank_one_universal` |
| Antisymmetric test | Squares | `gpb_antisym_sharp` |
| Two-vector bound | Squares | `sharpConstant_le_of_two_vector_repair` |

The files verify the conditional implication in Theorem 11. The spectral formula for its least budget, the equality construction in Proposition 7, the asymptotic expansion, the sharpness example for Proposition 10 and the exact optimization of the earlier example are analytic arguments in this paper. The formal comparison with the radical does not depend on its identification with the earlier ratio. No search value is used as a proof.

The file `repro_manifest.json` includes the sources, hashes and a Python replay script. In the specified Mathlib environment the script builds both shared modules from source, checks each proof separately and compares the axiom reports with the recorded declarations.

## References

[1] R. Ganardi, M. Miller, T. Paterek and M. Żukowski. Hierarchy of correlation quantifiers comparable to negativity. Quantum 6, 654 (2022). [arXiv:2111.11887v2](https://arxiv.org/html/2111.11887v2).

[2] S. Ishizaka. Binegativity and geometry of entangled states in two qubits. Physical Review A 69, 020301(R) (2004). [arXiv:quant-ph/0308056](https://arxiv.org/abs/quant-ph/0308056).

[3] The Omega Institute, trureturing. Negativity and the partial transpose distance to the PPT states. Problem note and exact-distance calculation (2026). [Problem note](https://raw.githubusercontent.com/the-omega-institute/trureturing/41f0230da4fea30995b16952f1afb20e31af006b/Problems/ganardi-2022-negativity-ppt-distance.md).

[4] The Omega Institute, trureturing. Two-qutrit counterexample to the negativity conjecture. Proof and definitions (2026). [Source module](https://raw.githubusercontent.com/the-omega-institute/trureturing/41f0230da4fea30995b16952f1afb20e31af006b/D5/S3/Quantum/Entanglement/NegativityPartialTransposeDistanceRefutation.lean).

[5] L. Lami, F. A. Mele and B. Regula. Computable entanglement cost under positive partial transpose operations. Physical Review Letters 134, 090202 (2025). [arXiv:2405.09613v2](https://arxiv.org/html/2405.09613v2).
