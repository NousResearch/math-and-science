import Mathlib

namespace E6InstantonComplex

noncomputable section

/-!
# The Exceptional $(E_6 \cdot \mathrm{U}(1))$-Instanton Elliptic Symbol Complex on $\mathfrak{h}_3(\mathbb{O}_{\mathbb{C}}) \cong \mathbb{C}^{27} \cong \mathbb{R}^{54}$

Direct sequel to the $F_4$-instanton complex (Open Problem 2): consider the compact exceptional
Hermitian symmetric space $E_7 / (E_6 \cdot \mathrm{U}(1))$ with real isotropy representation
$V = \mathfrak{h}_3(\mathbb{O}_{\mathbb{C}}) = \mathfrak{h}_3(\mathbb{O}) \oplus i\,\mathfrak{h}_3(\mathbb{O}) \cong \mathbb{R}^{54}$.

The 78-dimensional compact Lie algebra $\mathfrak{e}_6 \subset \mathfrak{so}(54)$ is spanned by
the 52 real inner derivations $D_{A,B}$ (acting diagonally on real and imaginary parts) and the
26 skew-Hermitian traceless Jordan multiplications $i\,L_A$ ($A \in \mathfrak{h}_3^0(\mathbb{O})$).
Adjoining the 1-dimensional complex structure $J = i\,I_{27}$ yields the 79-dimensional full
isotropy algebra $\mathfrak{g} = \mathfrak{e}_6 \oplus \mathfrak{u}(1) \subset \mathfrak{so}(54)$.

Quotienting $\Lambda^\bullet(V^*)$ by the exterior ideal $\langle \mathfrak{g} \rangle$ gives:
$$0 \longrightarrow \mathbf{1} \xrightarrow{d_0(\xi)} \mathbf{54} \xrightarrow{d_1(\xi)}
  \mathbf{1352} \xrightarrow{d_2(\xi)} \mathbf{20592}.$$
-/

abbrev Octonion := Fin 8 → ℝ

def fanoMul : Fin 8 → Fin 8 → ℝ × Fin 8
  | 0, j => (1, j)
  | i, 0 => (1, i)
  | 1, 1 => (-1, 0) | 2, 2 => (-1, 0) | 3, 3 => (-1, 0) | 4, 4 => (-1, 0)
  | 5, 5 => (-1, 0) | 6, 6 => (-1, 0) | 7, 7 => (-1, 0)
  | 1, 2 => (1, 3)  | 2, 1 => (-1, 3) | 2, 3 => (1, 1)  | 3, 2 => (-1, 1) | 3, 1 => (1, 2)  | 1, 3 => (-1, 2)
  | 1, 4 => (1, 5)  | 4, 1 => (-1, 5) | 4, 5 => (1, 1)  | 5, 4 => (-1, 1) | 5, 1 => (1, 4)  | 1, 5 => (-1, 4)
  | 1, 7 => (1, 6)  | 7, 1 => (-1, 6) | 7, 6 => (1, 1)  | 6, 7 => (-1, 1) | 6, 1 => (1, 7)  | 1, 6 => (-1, 7)
  | 2, 4 => (1, 6)  | 4, 2 => (-1, 6) | 4, 6 => (1, 2)  | 6, 4 => (-1, 2) | 6, 2 => (1, 4)  | 2, 6 => (-1, 4)
  | 2, 5 => (1, 7)  | 5, 2 => (-1, 7) | 5, 7 => (1, 2)  | 7, 5 => (-1, 2) | 7, 2 => (1, 5)  | 2, 7 => (-1, 5)
  | 3, 4 => (1, 7)  | 4, 3 => (-1, 7) | 4, 7 => (1, 3)  | 7, 4 => (-1, 3) | 7, 3 => (1, 4)  | 3, 7 => (-1, 4)
  | 3, 6 => (1, 5)  | 6, 3 => (-1, 5) | 6, 5 => (1, 3)  | 5, 6 => (-1, 3) | 5, 3 => (1, 6)  | 3, 5 => (-1, 6)
  | _, _ => (0, 0)

def omul (x y : Octonion) : Octonion :=
  fun k => ∑ i : Fin 8, ∑ j : Fin 8,
    if (fanoMul i j).2 = k then (fanoMul i j).1 * x i * y j else 0

def oconj (x : Octonion) : Octonion :=
  fun i => if i = 0 then x 0 else -x i

def odot (x y : Octonion) : ℝ :=
  ∑ i : Fin 8, x i * y i

structure Albert where
  a : ℝ
  b : ℝ
  c : ℝ
  x : Octonion
  y : Octonion
  z : Octonion

def Albert.sub (X Y : Albert) : Albert where
  a := X.a - Y.a; b := X.b - Y.b; c := X.c - Y.c
  x := fun i => X.x i - Y.x i; y := fun i => X.y i - Y.y i; z := fun i => X.z i - Y.z i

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

def jtrace (X : Albert) : ℝ := X.a + X.b + X.c

def jinner (X Y : Albert) : ℝ := (1 / 2 : ℝ) * jtrace (jmul X Y)

def jderiv (A B W : Albert) : Albert :=
  Albert.sub (jmul A (jmul B W)) (jmul B (jmul A W))

/-- Orthonormal basis of the 27-dimensional Euclidean Albert algebra $\mathfrak{h}_3(\mathbb{O})$
    under the inner product $\langle X, Y \rangle = \frac{1}{2}\mathrm{tr}(X \circ Y)$. -/
noncomputable def toAlbert27 (u : Fin 27 → ℝ) : Albert where
  a := Real.sqrt 2 * u 0
  b := Real.sqrt 2 * u 1
  c := Real.sqrt 2 * u 2
  x := fun i => u ⟨3 + i.val, by omega⟩
  y := fun i => u ⟨11 + i.val, by omega⟩
  z := fun i => u ⟨19 + i.val, by omega⟩

/-- The 54-dimensional real space $V = \mathfrak{h}_3(\mathbb{O}) \oplus i\,\mathfrak{h}_3(\mathbb{O}) \cong \mathbb{C}^{27}$. -/
abbrev V := EuclideanSpace ℝ (Fin 54)

noncomputable def reAlbert (v : V) : Albert :=
  toAlbert27 (fun i => v ⟨i.val, by omega⟩)

noncomputable def imAlbert (v : V) : Albert :=
  toAlbert27 (fun i => v ⟨27 + i.val, by omega⟩)

abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 54 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def eVec (i : Fin 54) : V :=
  (EuclideanSpace.equiv (Fin 54) ℝ).symm (Pi.single i 1)

/-- Diagonal inner-derivation 2-form $D_{A,B} \oplus D_{A,B} \in \Lambda^2(V^*)$ for $A, B \in \mathfrak{h}_3(\mathbb{O})$. -/
noncomputable def f4DerivForm (A B : Albert) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t =>
    let u := eVec (t.1 0)
    let v := eVec (t.1 1)
    jinner (jderiv A B (reAlbert u)) (reAlbert v) +
    jinner (jderiv A B (imAlbert u)) (imAlbert v)

/-- Skew-Hermitian multiplication 2-form $i\,L_A \in \Lambda^2(V^*)$:
    $(i\,L_A)(X + iY) = -(A \circ Y) + i(A \circ X)$. -/
noncomputable def iJordanForm (A : Albert) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t =>
    let u := eVec (t.1 0)
    let v := eVec (t.1 1)
    jinner (jmul A (reAlbert u)) (imAlbert v) -
    jinner (jmul A (imAlbert u)) (reAlbert v)

/-- The identity element $I \in \mathfrak{h}_3(\mathbb{O})$, giving the Kähler form $\omega_J = i\,L_I \in \mathfrak{u}(1)$. -/
def albertOne : Albert where
  a := 1; b := 1; c := 1
  x := fun _ => 0; y := fun _ => 0; z := fun _ => 0

noncomputable def kahlerForm : Form 2 := iJordanForm albertOne

/-- The 78-dimensional compact Lie algebra $\mathfrak{e}_6 \subset \mathfrak{so}(54)$. -/
noncomputable def e6Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (
    { ω : Form 2 | ∃ A B : Albert, ω = f4DerivForm A B } ∪
    { ω : Form 2 | ∃ A : Albert, jtrace A = 0 ∧ ω = iJordanForm A })

/-- The 79-dimensional full isotropy algebra $\mathfrak{e}_6 \oplus \mathfrak{u}(1) \subset \mathfrak{so}(54)$
    of the compact exceptional Hermitian symmetric space $E_7 / (E_6 \cdot \mathrm{U}(1))$. -/
noncomputable def e6u1Subspace : Submodule ℝ (Form 2) :=
  e6Subspace ⊔ Submodule.span ℝ {kahlerForm}

noncomputable def Q2 : Submodule ℝ (Form 2) := e6u1Subspaceᗮ
noncomputable def Q2_e6 : Submodule ℝ (Form 2) := e6Subspaceᗮ

noncomputable def W3_e6 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e6Subspace ∧ η = wedge1 ξ ω }

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e6u1Subspace ∧ η = wedge1 ξ ω }

noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ

noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 :=
  (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 :=
  (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)

noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
noncomputable def M3 (ξ : V) : Q3 →ₗ[ℝ] Q3 := (d2 ξ).comp (LinearMap.adjoint (d2 ξ))

/-- A polynomial map `D : V → Q3 →ₗ[ℝ] Q3` is homogeneous of degree `deg` if every matrix entry
    `⟨D(ξ) u, v⟩` is given by a homogeneous multivariate polynomial of total degree `deg` in `ξ`. -/
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop :=
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 54) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional $(E_6 \cdot \mathrm{U}(1))$-Instanton Elliptic Symbol Complex on
    $\mathfrak{h}_3(\mathbb{O}_{\mathbb{C}}) \cong \mathbb{C}^{27} \cong \mathbb{R}^{54}$. -/
theorem main_theorem :
    Module.finrank ℝ e6Subspace = 78 ∧
    Module.finrank ℝ e6u1Subspace = 79 ∧
    Module.finrank ℝ Q2 = 1352 ∧
    W3_e6 = W3 ∧
    Module.finrank ℝ W3 = 4212 ∧
    Module.finrank ℝ Q3 = 20592 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3),
      deg ≤ 40 ∧
      IsHomogeneousPolySymbol deg D3 ∧
      (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧
      (∀ ξ : V, ξ ≠ 0 →
        LinearMap.ker (d0 ξ) = ⊥ ∧
        LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧
        LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧
        LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧
        LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧
        LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧
        LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧
        LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  sorry

end

end E6InstantonComplex
