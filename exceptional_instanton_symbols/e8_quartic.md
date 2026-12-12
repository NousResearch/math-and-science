# E VIII quartic ideal and the fourth symbol map

`python3 e8_quartic.py` computes the full and projected quartic ideal dimensions in the paper’s E VIII quartic rank row from the frozen model. It uses Python 3.9+ and the sibling `e8_dimensions.py`. `--blocks` prints the weight representative, orbit size, full rank and projected rank for each supported class. The script checks the SHA-256 digests of `Challenge.lean`, `Model.lean`, `SplitModel.lean` and `QuarticEntry.lean` before computing.

| Quantity | Exact result |
| --- | ---: |
| Full quartic ideal dimension | 951,956 |
| Quartic ideal after deleting the empty-mask axis | 936,844 |
| Dimension lost on deletion | 15,112 |
| Rank of $d_3$ at this split axis | 318,263 |

## The split forms and the compact model

Index the split covector basis by the 128 even subsets of eight fermionic modes, ordered by their numeric masks. The 120 split two-forms $h_g$ are the matrices $B\rho(X_g)$. The eight diagonal generators have eigenvalues $\pm1$. Each ordered pair of distinct modes contributes a creation–annihilation generator, and each unordered pair contributes a pair-creation and a pair-annihilation generator. The invariant pairing $B$ pairs $m$ with $m^c$. Its coefficient $\epsilon(m)$ is the exterior sign of $(m,m^c)$ times $(-1)^{|m|/2}$. The checker constructs the full alternating matrix before retaining its upper triangle. [SplitModel.lean](lean/e8-so16-instanton-elliptic-complex/src/Lemmas/SplitModel.lean) · [Model.lean](lean/e8-so16-instanton-elliptic-complex/src/Lemmas/Model.lean)

For each even mask $m<128$, the split vector rows $(m,m^c)$ and compact vector columns $(j,j+64)$ give the block $P_m=\bigl(\begin{smallmatrix}1&i\\ \epsilon(m)&-i\epsilon(m)\end{smallmatrix}\bigr)$, where $j$ is the index of $m$ among those 64 masks. Covectors pull back by the ordinary transpose $P^T$. In particular the empty-mask axis pulls back to $e^0+i e^{64}$. For the eight diagonal generators use $K_g=i h_g$. Within each ordered quartet of split generators use $K=(h_0-h_1, i(h_0+h_1), h_2+h_3, i(h_2-h_3))$, with local indices $0,1,2,3$. The checker verifies $P^T K_gP=2H_g$ for all 120 compact matrices $H_g$ with integer real and imaginary coefficients. Each $P_m$ and each of the two generator-pair changes has determinant $\pm2i$. This gives equality of the two complex generator spans and identifies their exterior ideals in every degree.

## Exact elimination and the deletion

The columns are $e^a\wedge e^b\wedge h_g$ for $a<b$, giving $120\binom{128}{2}=975{,}360$ columns. For a nonzero coefficient $h_g[c,d]$, use the sign of the permutation sorting $(a,b,c,d)$ and omit repeated masks. A row has weight given by the eight componentwise sums of the four mask incidence vectors. All terms in any one column have the same weight. Distinct weights give disjoint matrix blocks. [QuarticEntry.lean](lean/e8-so16-instanton-elliptic-complex/src/Lemmas/QuarticEntry.lean)

The seven adjacent mode swaps generate $S_8$ and fix the empty mask. Swapping modes $j,j+1$ multiplies an exterior basis element by $-1$ if both modes occur. Reordering each transformed wedge pair contributes its own sorting sign. The checker verifies that every swap sends each split form to a signed split generator. Hence each sorted weight represents all its coordinate permutations for both the full and deleted matrix. Of the 495 sorted weights in $\{0,1,2,3,4\}^8$, 84 contain columns. The checker compares each individual weight’s number of source columns with its representative. Their multinomial orbit sizes account for all 975,360 source columns.

Within each representative, exact integer row elimination first inserts all rows omitting the empty mask, then all rows containing it. A pivot cancellation uses a nonzero multiple of the current row minus a multiple of a stored row and divides by the common divisor of the residual entries. This preserves the span over $\mathbb Q$. Distinct leading pivots are independent, and every input row is included, so the pivot counts give both rank bounds. The matrices have integer entries and the same ranks over $\mathbb C$. For example, weight $(2,2,2,2,2,2,2,2)$ has 2,304 columns and full/projected ranks 2,100 and 2,065.

## From the split axis to real covectors

Write $I_4$ for the quartic ideal. Projection away from a covector axis $x$ has kernel $U=x\wedge\Lambda^3$. On the quotient exterior algebra the image of multiplication by $x$ is $(U+I_4)/I_4$. The dimension of $U\cap I_4$ is the deletion loss 15,112. Hence the split-axis rank is $\binom{127}{3}-15{,}112=318{,}263$.

The seven mask translations $m\mapsto m\mathbin{\mathrm{xor}}(3\ll j)$ generate all even translations. The checker verifies that each sends every split form to a signed generator and that the orbit of zero contains all 128 masks. All split axes therefore have this rank. Each split generator is homogeneous, so the diagonal action $e^m\mapsto t^m e^m$ preserves the ideal because the ordinary sum of the two numeric masks is constant on each generator by its componentwise weight. For any nonzero complex covector, rescaling its orbit by $t^{-a}$, with $a$ its smallest supported mask, gives a nonzero multiple of that axis as $t\to0^+$. A nonzero minor at the limit gives rank at least 318,263 along this orbit and at the original covector.

The invertible change of basis above transports this lower bound to the complexification of each nonzero compact real covector. On the real model the orthogonal representatives identify each quotient with the complement of its ideal. Consequently the real projected operator has the same rank as its quotient multiplication after scalar extension. This supplies the uniform $d_3$ bound in `RealBounds`. The Python calculation and the frozen Lean theorem have distinct verification records.

The [neutral weight calculation](e8_neutral/README.md) gives the full 128-coordinate deletion profile in one weight block. It includes both a physical generator calculation and a replay of the literal matrix exported by Lean.
