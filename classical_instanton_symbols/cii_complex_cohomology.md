# Cohomology at complex covectors of C II(1,q)

The manuscript gives a real symbol theorem and the complex example $x_0$. Here is the entire complex rank stratification for the same flat exterior quotient. In the paper's coordinates, write a covector as $s u+t v$, with $u,v\in E=\mathbb C^{2q}$, and set $r=\dim\langle u,v\rangle$. The real canonical covector has $r=2$. The complex example $x_0$ has $r=1$. See the [generators and example](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L740-L773) and [primitive quotient presentation](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L778-L817).

For $q\ge1$, let $b_j=\binom{2q}{j}$, with $b_j=0$ outside $0\le j\le 2q$, and put $p_k=b_k-b_{k-2}$ for $0\le k\le q$. In the table, $h^k$ means complex dimension. All $h^k$ for $k>q$ vanish.

| Tensor rank | $h^k$ for $0\le k<q$ | $h^q$ |
|---|---|---|
| Two | $0$ | $\dfrac{q+2}{q+1}b_q$ |
| One | $b_{k-1}-b_{k-2}$ | $(q+1)p_q-q(b_{q-1}-b_{q-2})$ |
| Zero | $(k+1)p_k$ | $(q+1)p_q$ |

For $q\ge2$, the projective locus with nonzero cohomology at any fixed degree $1\le k<q$ is exactly the rank-one Segre variety $\mathbb P^1\times\mathbb P^{2q-1}$. Degree $q$ has cohomology at every covector. For $q=1$, the sole positive degree is terminal and has dimension three at both nonzero ranks.

## Derivation

Write $R_k=\mathbb C[s,t]_k$, $L=\Omega\wedge(-)$, and $P^k=\Lambda^k E/L\Lambda^{k-2}E$. The quotient is $R_k\otimes P^k$ and the differential is multiplication by $s u+t v$ in the polynomial–exterior algebra. For $k\le q$ we have $\dim P^k=p_k$, and $P^{q+1}=0$ by the manuscript's [Lefschetz argument](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L823-L860). The homogeneous ideal then gives zero quotient in every higher degree. At the zero covector the differential vanishes.

**Rank two.** Choose a complement to the independent vectors $u,v$. The manuscript's [two-variable Koszul lemma](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L865-L905) applies with these as the first two basis vectors. Its proof uses only their independence, so it applies whether their span is isotropic or symplectic. This basis choice is used for the Koszul lemma alone. Keep the original $L$ for the lift. If $d\alpha=L\beta$ at $1\le k<q$, then $L d\beta=0$ and Lefschetz injectivity gives $d\beta=0$. Apply the Koszul lemma first at bidegree $(k+1,k-1)$ to write $\beta=d\gamma$, then at $(k,k)$ to write $\alpha-L\gamma=d\delta$. This proves exactness below $q$, including degree zero by injectivity of $1\mapsto s u+t v$. Euler counting gives the rank-two terminal entry, by the [same finite sum as for the real symbol](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/classical_instanton_symbols/paper.tex#L984-L1009).

**Rank one.** Change the polynomial basis so the differential is $sU$, where $U=u\wedge(-)$ and $u\ne0$. First consider $U$ on the uncolored $P^k$. On the full exterior algebra, contraction with a functional $f$ such that $f(u)=1$ satisfies $\iota_f U+U\iota_f=1$. For $1\le k<q$, lift a quotient cycle to $U\alpha=L\beta$. Then $LU\beta=0$, so Lefschetz injectivity in degree $k$ gives $U\beta=0$. The contraction identity writes $\beta=U\gamma$ and then $\alpha-L\gamma=U\delta$. Thus the uncolored complex is exact below $q$, with degree zero again injective.

Let $a_k=\operatorname{rank}(U:P^{k-1}\to P^k)$ and $a_0=0$. Exactness gives $a_{k+1}=p_k-a_k$ for $0\le k<q$, whence $a_k=b_{k-1}-b_{k-2}$. Multiplication by $s$ on $R_k$ is injective. Below $q$, the colored kernel has dimension $(k+1)a_k$, of which $k a_k$ is the incoming image. At degree $q$ the entire space is closed and the incoming image still has dimension $q a_q$. These are the middle and terminal entries in the table.

## Exact finite controls

Run `python3 check_cii_complex.py` from this directory. It builds the exterior ideal from the manuscript's original two-color quadrics and eliminates integer columns over $\mathbb Q$. For each degree it measures the incoming symbol rank as the rank increase when covector wedges are adjoined to the ideal. Extension from $\mathbb Q$ to $\mathbb C$ preserves these ranks at the chosen representatives. The controls include zero, two rank-one representatives and representatives of both plane types wherever they exist. At $q=4$, for example, the cohomology dimensions in degrees zero through four are $(0,1,7,20,98)$ at rank one and $(0,0,0,0,84)$ at rank two. The derivation covers arbitrary complex coefficients and all $q$; the script checks $1\le q\le4$. The rank stratification is a paper proof with independent finite controls. The released Lean declarations concern real covectors.
