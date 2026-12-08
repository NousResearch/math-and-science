import Mathlib

namespace F4InstantonComplex

noncomputable section

/-!
# The Exceptional $F_4$-Instanton Elliptic Complex on the 26-Dimensional Albert Algebra

We construct the 27-dimensional Euclidean Albert algebra $\mathfrak{h}_3(\mathbb{O})$ over the
octonions $\mathbb{O}$, its 26-dimensional traceless subspace $V = \mathfrak{h}_3^0(\mathbb{O})$,
and the 52-dimensional inner-derivation Lie algebra $\mathfrak{f}_4 \subset \Lambda^2(V^*)$.
Quotienting the exterior algebra $\Lambda^\bullet(V^*)$ by the exterior ideal
$\langle \mathfrak{f}_4 \rangle$ yields the canonical $F_4$-instanton sequence through the
four non-adjoint fundamental representations of $F_4$:
$$0 \longrightarrow \mathbf{1} \xrightarrow{d_0(\xi)} \mathbf{26} \xrightarrow{d_1(\xi)}
  \mathbf{273} \xrightarrow{d_2(\xi)} \mathbf{1274}.$$

`main_theorem` states:
1. The octonionic Hermitian $3 \times 3$ algebra satisfies the Jordan identity and its trace
   inner product makes `toAlbert : V →ₗ[ℝ] Albert` isometric with skew-symmetric inner derivations.
2. Exact representation dimensions: $\dim \mathfrak{f}_4 = 52$, $\dim Q_2 = 273$,
   $\dim(\mathfrak{f}_4 \wedge V^*) = 1326$, $\dim Q_3 = 1274$.
3. Exactness at $\mathbf{1}$, $\mathbf{26}$, and $\mathbf{273}$ for every $\xi \in V \setminus \{0\}$
   (across all $F_4$ orbit strata: rank-1 $\mathrm{Spin}(9)$, rank-2, and generic $\mathrm{Spin}(8)$).
4. Exact closed-form $\mathrm{Spin}(8)$-triality annihilating polynomial $L_2(\xi) P_\xi(L_2(\xi)) = 0$
   in terms of the two fundamental $F_4$-invariants $\|\xi\|^2$ and $\det(\xi)^2$, together with the
   uniform spectral bounds $\frac{3}{8}\|\xi\|^2 \le L_2(\xi)|_{(\mathrm{im}\, d_1(\xi))^\perp} \le \frac{7}{8}\|\xi\|^2$.
5. Completion via $D_3(\xi) = P_\xi(d_2(\xi) d_2(\xi)^\dagger) : Q_3 \to Q_3$ into a full, exact,
   palindromic 7-step real elliptic complex of total bundle rank $3148 < 4096$ (strictly below a
   single $\mathrm{Spin}(26)$ half-spinor).
-/

/-- The real octonions $\mathbb{O} \cong \mathbb{R}^8$ in the standard basis $e_0 = 1, e_1, \dots, e_7$. -/
abbrev Octonion := Fin 8 → ℝ

/-- Fano-plane basis multiplication `(sign, index)` for $e_i \cdot e_j = \text{sign} \cdot e_{\text{index}}$,
    using the standard Fano triples
    `(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)`. -/
def fanoMul : Fin 8 → Fin 8 → ℝ × Fin 8
  | 0, j => (1, j)
  | i, 0 => (1, i)
  | 1, 1 => (-1, 0) | 2, 2 => (-1, 0) | 3, 3 => (-1, 0) | 4, 4 => (-1, 0)
  | 5, 5 => (-1, 0) | 6, 6 => (-1, 0) | 7, 7 => (-1, 0)
  -- (1, 2, 3)
  | 1, 2 => (1, 3)  | 2, 1 => (-1, 3) | 2, 3 => (1, 1)  | 3, 2 => (-1, 1) | 3, 1 => (1, 2)  | 1, 3 => (-1, 2)
  -- (1, 4, 5)
  | 1, 4 => (1, 5)  | 4, 1 => (-1, 5) | 4, 5 => (1, 1)  | 5, 4 => (-1, 1) | 5, 1 => (1, 4)  | 1, 5 => (-1, 4)
  -- (1, 7, 6)
  | 1, 7 => (1, 6)  | 7, 1 => (-1, 6) | 7, 6 => (1, 1)  | 6, 7 => (-1, 1) | 6, 1 => (1, 7)  | 1, 6 => (-1, 7)
  -- (2, 4, 6)
  | 2, 4 => (1, 6)  | 4, 2 => (-1, 6) | 4, 6 => (1, 2)  | 6, 4 => (-1, 2) | 6, 2 => (1, 4)  | 2, 6 => (-1, 4)
  -- (2, 5, 7)
  | 2, 5 => (1, 7)  | 5, 2 => (-1, 7) | 5, 7 => (1, 2)  | 7, 5 => (-1, 2) | 7, 2 => (1, 5)  | 2, 7 => (-1, 5)
  -- (3, 4, 7)
  | 3, 4 => (1, 7)  | 4, 3 => (-1, 7) | 4, 7 => (1, 3)  | 7, 4 => (-1, 3) | 7, 3 => (1, 4)  | 3, 7 => (-1, 4)
  -- (3, 6, 5)
  | 3, 6 => (1, 5)  | 6, 3 => (-1, 5) | 6, 5 => (1, 3)  | 5, 6 => (-1, 3) | 5, 3 => (1, 6)  | 3, 5 => (-1, 6)
  | _, _ => (0, 0)

/-- Octonion multiplication. -/
def omul (x y : Octonion) : Octonion :=
  fun k => ∑ i : Fin 8, ∑ j : Fin 8,
    if (fanoMul i j).2 = k then (fanoMul i j).1 * x i * y j else 0

/-- Octonion conjugation: fixes $e_0$ and negates $e_1, \dots, e_7$. -/
def oconj (x : Octonion) : Octonion :=
  fun i => if i = 0 then x 0 else -x i

/-- Octonion Euclidean inner product $\langle x, y \rangle = \mathrm{Re}(x \bar{y})$. -/
def odot (x y : Octonion) : ℝ :=
  ∑ i : Fin 8, x i * y i

/-- The 27-dimensional Euclidean Albert algebra $\mathfrak{h}_3(\mathbb{O})$ of Hermitian
    $3 \times 3$ octonionic matrices
    `[[a, z, y*], [z*, b, x], [y, x*, c]]`. -/
structure Albert where
  a : ℝ
  b : ℝ
  c : ℝ
  x : Octonion
  y : Octonion
  z : Octonion

/-- Vector addition on $\mathfrak{h}_3(\mathbb{O})$. -/
def Albert.add (X Y : Albert) : Albert where
  a := X.a + Y.a
  b := X.b + Y.b
  c := X.c + Y.c
  x := fun i => X.x i + Y.x i
  y := fun i => X.y i + Y.y i
  z := fun i => X.z i + Y.z i

/-- Vector subtraction on $\mathfrak{h}_3(\mathbb{O})$. -/
def Albert.sub (X Y : Albert) : Albert where
  a := X.a - Y.a
  b := X.b - Y.b
  c := X.c - Y.c
  x := fun i => X.x i - Y.x i
  y := fun i => X.y i - Y.y i
  z := fun i => X.z i - Y.z i

/-- Scalar multiplication on $\mathfrak{h}_3(\mathbb{O})$. -/
def Albert.smul (r : ℝ) (X : Albert) : Albert where
  a := r * X.a
  b := r * X.b
  c := r * X.c
  x := fun i => r * X.x i
  y := fun i => r * X.y i
  z := fun i => r * X.z i

/-- Jordan product $X \circ Y = \frac{1}{2}(XY + YX)$ on $\mathfrak{h}_3(\mathbb{O})$. -/
def jmul (X Y : Albert) : Albert where
  a := X.a * Y.a + odot X.z Y.z + odot X.y Y.y
  b := X.b * Y.b + odot X.z Y.z + odot X.x Y.x
  c := X.c * Y.c + odot X.y Y.y + odot X.x Y.x
  x := fun i => (1 / 2 : ℝ) * (
    omul (oconj X.z) (oconj Y.y) i + omul (oconj Y.z) (oconj X.y) i +
    (X.b + X.c) * Y.x i + (Y.b + Y.c) * X.x i)
  y := fun i => (1 / 2 : ℝ) * (
    omul (oconj X.x) (oconj Y.z) i + omul (oconj Y.x) (oconj X.z) i +
    (X.c + X.a) * Y.y i + (Y.c + Y.a) * X.y i)
  z := fun i => (1 / 2 : ℝ) * (
    omul (oconj X.y) (oconj Y.x) i + omul (oconj Y.y) (oconj X.x) i +
    (X.a + X.b) * Y.z i + (Y.a + Y.b) * X.z i)

/-- Trace $\mathrm{tr}(X) = a + b + c$ on $\mathfrak{h}_3(\mathbb{O})$. -/
def jtrace (X : Albert) : ℝ := X.a + X.b + X.c

/-- Freudenthal cubic determinant $\det(X) = abc + 2\,\mathrm{Re}((zx)y) - a|x|^2 - b|y|^2 - c|z|^2$. -/
def jdet (X : Albert) : ℝ :=
  X.a * X.b * X.c + 2 * omul (omul X.z X.x) X.y 0
    - X.a * odot X.x X.x - X.b * odot X.y X.y - X.c * odot X.z X.z

/-- Inner derivation $D_{A,B}(W) = [L_A, L_B](W) = A \circ (B \circ W) - B \circ (A \circ W)$
    of the Albert algebra $\mathfrak{h}_3(\mathbb{O})$. -/
def jderiv (A B W : Albert) : Albert :=
  Albert.sub (jmul A (jmul B W)) (jmul B (jmul A W))

/-- The 26-dimensional Euclidean space $V \cong \mathfrak{h}_3^0(\mathbb{O})$. -/
abbrev V := EuclideanSpace ℝ (Fin 26)

/-- Isometric embedding of $V = \mathbb{R}^{26}$ onto the traceless Albert algebra $\mathfrak{h}_3^0(\mathbb{O})$
    with inner product $\langle X, Y \rangle = \frac{1}{2}\mathrm{tr}(X \circ Y)$:
    - coordinate `0` $\mapsto \mathrm{diag}(1, -1, 0)$,
    - coordinate `1` $\mapsto \frac{1}{\sqrt{3}}\mathrm{diag}(1, 1, -2)$,
    - coordinates `2..9`, `10..17`, `18..25` $\mapsto$ the `x`, `y`, `z` octonion slots. -/
noncomputable def toAlbert (v : V) : Albert where
  a := v 0 + v 1 / Real.sqrt 3
  b := -v 0 + v 1 / Real.sqrt 3
  c := -2 * v 1 / Real.sqrt 3
  x := fun i => v ⟨2 + i.val, by omega⟩
  y := fun i => v ⟨10 + i.val, by omega⟩
  z := fun i => v ⟨18 + i.val, by omega⟩

/-- Strictly increasing $k$-tuples in `Fin 26`, indexing an orthonormal basis of $\Lambda^k(V^*)$. -/
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 26 // StrictMono t }

/-- The Euclidean space of exterior $k$-forms $\Lambda^k(V^*)$ on $V = \mathbb{R}^{26}$. -/
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

/-- Exterior multiplication $\omega \mapsto \xi \wedge \omega : \Lambda^k(V^*) \to \Lambda^{k+1}(V^*)$. -/
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by
    ext t
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by
    ext t
    simp [Finset.mul_sum, mul_left_comm]

/-- The $i$-th standard orthonormal basis vector of $V = \mathbb{R}^{26}$. -/
noncomputable def eVec (i : Fin 26) : V :=
  (EuclideanSpace.equiv (Fin 26) ℝ).symm (Pi.single i 1)

/-- The inner-derivation 2-form $\omega_{A,B}(e_i, e_j) = \frac{1}{2}\mathrm{tr}(D_{A,B}(e_i) \circ e_j)$
    in $\Lambda^2(V^*)$ for $A, B \in V$. -/
noncomputable def derivForm (A B : V) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t =>
    (1 / 2 : ℝ) * jtrace (jmul
      (jderiv (toAlbert A) (toAlbert B) (toAlbert (eVec (t.1 0))))
      (toAlbert (eVec (t.1 1))))

/-- The 52-dimensional Lie algebra $\mathfrak{f}_4 = \mathrm{Der}(\mathfrak{h}_3(\mathbb{O}))$
    embedded inside $\Lambda^2(V^*) \cong \mathfrak{so}(26)$. -/
noncomputable def f4Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ { ω : Form 2 | ∃ A B : V, ω = derivForm A B }

/-- The 273-dimensional $F_4$-instanton complement $Q_2 = \mathfrak{f}_4^\perp \subset \Lambda^2(V^*)$. -/
noncomputable def Q2 : Submodule ℝ (Form 2) := f4Subspaceᗮ

/-- The degree-3 exterior ideal slice $W_3 = \mathrm{span}(\mathfrak{f}_4 \wedge V^*) \subset \Lambda^3(V^*)$. -/
noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ f4Subspace ∧ η = wedge1 ξ ω }

/-- The 1274-dimensional degree-3 quotient bundle $Q_3 = W_3^\perp \subset \Lambda^3(V^*)$. -/
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ

/-- Degree-0 symbol $d_0(\xi) : \mathbf{1} \to \mathbf{26}$. -/
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 :=
  wedge1 ξ

/-- Degree-1 $F_4$-instanton symbol $d_1(\xi) : \mathbf{26} \to \mathbf{273}$. -/
def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 :=
  (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)

/-- Degree-2 $F_4$-instanton compatibility symbol $d_2(\xi) : \mathbf{273} \to \mathbf{1274}$. -/
def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 :=
  (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)

/-- The self-adjoint $F_4$-instanton Laplacian $L_2(\xi) = d_2(\xi)^\dagger \circ d_2(\xi)$ on $\mathbf{273}$. -/
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 :=
  (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)

/-- The dual self-adjoint operator $M_3(\xi) = d_2(\xi) \circ d_2(\xi)^\dagger$ on $\mathbf{1274}$. -/
noncomputable def M3 (ξ : V) : Q3 →ₗ[ℝ] Q3 :=
  (d2 ξ).comp (LinearMap.adjoint (d2 ξ))

/-- The explicit monic degree-8 $F_4$-invariant $\mathrm{Spin}(8)$-triality polynomial $P_{q_2, q_3}(T)$
    evaluated on a linear endomorphism `T : E →ₗ[ℝ] E`:
    $$P_{q_2, q_3}(T) = \Bigl(T - \frac{3}{8}q_2\Bigr)\Bigl(T - \frac{7}{8}q_2\Bigr)
      \left[\Bigl(T - \frac{3}{4}q_2\Bigr)\Bigl(T - \frac{15}{32}q_2\Bigr)^2 + \Bigl(\frac{9}{32}\Bigr)^3 q_3^2\right]
      \left[\Bigl(T - \frac{7}{12}q_2\Bigr)\Bigl(T - \frac{77}{96}q_2\Bigr)^2 - \Bigl(\frac{7}{32}\Bigr)^3 q_3^2\right].$$ -/
noncomputable def evalTrialityPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q2 q3 : ℝ) (T : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  let I : E →ₗ[ℝ] E := LinearMap.id
  let F1 := T - ((3 / 8 : ℝ) * q2) • I
  let F2 := T - ((7 / 8 : ℝ) * q2) • I
  let A56 := T - ((3 / 4 : ℝ) * q2) • I
  let B56 := T - ((15 / 32 : ℝ) * q2) • I
  let F56 := A56.comp (B56.comp B56) + (((9 / 32 : ℝ) ^ 3) * q3 ^ 2) • I
  let A8 := T - ((7 / 12 : ℝ) * q2) • I
  let B8 := T - ((77 / 96 : ℝ) * q2) • I
  let F8 := A8.comp (B8.comp B8) - (((7 / 32 : ℝ) ^ 3) * q3 ^ 2) • I
  F1.comp (F2.comp (F56.comp F8))

/-- The explicit $F_4$-equivariant middle differential symbol
    $D_3(\xi) = P_{\|\xi\|^2, \det(\xi)}(d_2(\xi) d_2(\xi)^\dagger) : \mathbf{1274} \to \mathbf{1274}$. -/
noncomputable def D3 (ξ : V) : Q3 →ₗ[ℝ] Q3 :=
  evalTrialityPoly (‖ξ‖ ^ 2) (jdet (toAlbert ξ)) (M3 ξ)

/-- Main theorem: The Exceptional $F_4$-Instanton Elliptic Complex on the 26-Dimensional Albert Algebra. -/
theorem main_theorem :
    -- (1) Albert algebra Jordan identity, isometric embedding, and skew-symmetry of inner derivations
    (∀ X Y : Albert,
      jmul X Y = jmul Y X ∧
      jmul (jmul (jmul X X) Y) X = jmul (jmul X X) (jmul Y X)) ∧
    (∀ v w : V,
      @inner ℝ V _ v w = (1 / 2 : ℝ) * jtrace (jmul (toAlbert v) (toAlbert w))) ∧
    (∀ A B u v : V,
      jtrace (jmul (jderiv (toAlbert A) (toAlbert B) (toAlbert u)) (toAlbert v)) +
      jtrace (jmul (toAlbert u) (jderiv (toAlbert A) (toAlbert B) (toAlbert v))) = 0) ∧
    -- (2) Exact fundamental representation dimensions (total palindromic rank 3148 < 4096)
    Module.finrank ℝ f4Subspace = 52 ∧
    Module.finrank ℝ Q2 = 273 ∧
    Module.finrank ℝ W3 = 1326 ∧
    Module.finrank ℝ Q3 = 1274 ∧
    -- (3) Exact closed-form Spin(8)-triality polynomial annihilation & uniform spectral bounds on Q2 (273)
    (∀ ξ : V,
      (L2 ξ).comp (evalTrialityPoly (‖ξ‖ ^ 2) (jdet (toAlbert ξ)) (L2 ξ)) = 0) ∧
    (∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      (3 / 8 : ℝ) * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∀ (ξ : V) (ω : Q2),
      @inner ℝ Q2 _ (L2 ξ ω) ω ≤ (7 / 8 : ℝ) * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2) ∧
    -- (4) Full 7-step palindromic exactness across every nonzero ξ ∈ h_3^0(O) \ {0}:
    --     0 → 1 → 26 → 273 → 1274 -(D3)-> 1274 → 273 → 26 → 1 → 0
    (∀ ξ : V, ξ ≠ 0 →
      LinearMap.ker (d0 ξ) = ⊥ ∧
      LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧
      LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧
      LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧
      LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧
      LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧
      LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧
      LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤) := by
  sorry

end

end F4InstantonComplex
