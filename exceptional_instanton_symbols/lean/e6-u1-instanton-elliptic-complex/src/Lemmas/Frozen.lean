import Mathlib
namespace E6InstantonComplex
noncomputable section
abbrev Octonion := Fin 8 → ℝ
def fanoMul : Fin 8 → Fin 8 → ℝ × Fin 8
  | 0, j => (1, j)
  | i, 0 => (1, i)
  | 1, 1 => (-1, 0) | 2, 2 => (-1, 0) | 3, 3 => (-1, 0) | 4, 4 => (-1, 0)
  | 5, 5 => (-1, 0) | 6, 6 => (-1, 0) | 7, 7 => (-1, 0)
  | 1, 2 => (1, 3) | 2, 1 => (-1, 3) | 2, 3 => (1, 1) | 3, 2 => (-1, 1) | 3, 1 => (1, 2) | 1, 3 => (-1, 2)
  | 1, 4 => (1, 5) | 4, 1 => (-1, 5) | 4, 5 => (1, 1) | 5, 4 => (-1, 1) | 5, 1 => (1, 4) | 1, 5 => (-1, 4)
  | 1, 7 => (1, 6)  | 7, 1 => (-1, 6) | 7, 6 => (1, 1) | 6, 7 => (-1, 1) | 6, 1 => (1, 7) | 1, 6 => (-1, 7)
  | 2, 4 => (1, 6)  | 4, 2 => (-1, 6) | 4, 6 => (1, 2) | 6, 4 => (-1, 2) | 6, 2 => (1, 4) | 2, 6 => (-1, 4)
  | 2, 5 => (1, 7)  | 5, 2 => (-1, 7) | 5, 7 => (1, 2) | 7, 5 => (-1, 2) | 7, 2 => (1, 5) | 2, 7 => (-1, 5)
  | 3, 4 => (1, 7)  | 4, 3 => (-1, 7) | 4, 7 => (1, 3) | 7, 4 => (-1, 3) | 7, 3 => (1, 4) | 3, 7 => (-1, 4)
  | 3, 6 => (1, 5)  | 6, 3 => (-1, 5) | 6, 5 => (1, 3) | 5, 6 => (-1, 3) | 5, 3 => (1, 6) | 3, 5 => (-1, 6)
  | _, _ => (0, 0)
def omul (x y : Octonion) : Octonion := fun k => ∑ i : Fin 8, ∑ j : Fin 8, if (fanoMul i j).2 = k then (fanoMul i j).1 * x i * y j else 0
def oconj (x : Octonion) : Octonion := fun i => if i = 0 then x 0 else -x i
def odot (x y : Octonion) : ℝ := ∑ i : Fin 8, x i * y i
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
  x := fun i => (1 / 2 : ℝ) * (omul (oconj X.z) (oconj Y.y) i + omul (oconj Y.z) (oconj X.y) i + (X.b + X.c) * Y.x i + (Y.b + Y.c) * X.x i)
  y := fun i => (1 / 2 : ℝ) * (omul (oconj X.x) (oconj Y.z) i + omul (oconj Y.x) (oconj X.z) i + (X.c + X.a) * Y.y i + (Y.c + Y.a) * X.y i)
  z := fun i => (1 / 2 : ℝ) * (omul (oconj X.y) (oconj Y.x) i + omul (oconj Y.y) (oconj X.x) i + (X.a + X.b) * Y.z i + (Y.a + Y.b) * X.z i)
def jtrace (X : Albert) : ℝ := X.a + X.b + X.c
def jinner (X Y : Albert) : ℝ := (1 / 2 : ℝ) * jtrace (jmul X Y)
def jderiv (A B W : Albert) : Albert := Albert.sub (jmul A (jmul B W)) (jmul B (jmul A W))
noncomputable def toAlbert27 (u : Fin 27 → ℝ) : Albert where
  a := Real.sqrt 2 * u 0
  b := Real.sqrt 2 * u 1
  c := Real.sqrt 2 * u 2
  x := fun i => u ⟨3 + i.val, by omega⟩
  y := fun i => u ⟨11 + i.val, by omega⟩
  z := fun i => u ⟨19 + i.val, by omega⟩
abbrev V := EuclideanSpace ℝ (Fin 54)
noncomputable def reAlbert (v : V) : Albert := toAlbert27 (fun i => v ⟨i.val, by omega⟩)
noncomputable def imAlbert (v : V) : Albert := toAlbert27 (fun i => v ⟨27 + i.val, by omega⟩)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 54 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def eVec (i : Fin 54) : V := (EuclideanSpace.equiv (Fin 54) ℝ).symm (Pi.single i 1)
noncomputable def f4DerivForm (A B : Albert) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t =>
  let u := eVec (t.1 0)
  let v := eVec (t.1 1)
  jinner (jderiv A B (reAlbert u)) (reAlbert v) + jinner (jderiv A B (imAlbert u)) (imAlbert v)
noncomputable def iJordanForm (A : Albert) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t =>
  let u := eVec (t.1 0)
  let v := eVec (t.1 1)
  jinner (jmul A (reAlbert u)) (imAlbert v) - jinner (jmul A (imAlbert u)) (reAlbert v)
def albertOne : Albert where
  a := 1; b := 1; c := 1
  x := fun _ => 0; y := fun _ => 0; z := fun _ => 0
noncomputable def kahlerForm : Form 2 := iJordanForm albertOne
noncomputable def e6Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ ({ ω : Form 2 | ∃ A B : Albert, ω = f4DerivForm A B } ∪ { ω : Form 2 | ∃ A : Albert, jtrace A = 0 ∧ ω = iJordanForm A })
noncomputable def e6u1Subspace : Submodule ℝ (Form 2) := e6Subspace ⊔ Submodule.span ℝ {kahlerForm}
noncomputable def Q2 : Submodule ℝ (Form 2) := e6u1Subspaceᗮ
noncomputable def Q2_e6 : Submodule ℝ (Form 2) := e6Subspaceᗮ
noncomputable def W3_e6 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e6Subspace ∧ η = wedge1 ξ ω }
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e6u1Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
noncomputable def M3 (ξ : V) : Q3 →ₗ[ℝ] Q3 := (d2 ξ).comp (LinearMap.adjoint (d2 ξ))
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 54) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
theorem albertMetric (u v : Fin 27 → ℝ) : jinner (toAlbert27 u) (toAlbert27 v) = ∑ i, u i * v i := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp [jinner, jtrace, jmul, odot, toAlbert27, Fin.sum_univ_succ, Fin.val_succ]
  ring_nf
  rw [h]
  ring
end
end E6InstantonComplex
