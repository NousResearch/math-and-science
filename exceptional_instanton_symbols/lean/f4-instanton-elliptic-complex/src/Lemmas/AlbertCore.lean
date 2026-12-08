import Mathlib
namespace F4InstantonComplex
noncomputable section
abbrev Octonion := Fin 8 → ℝ
def fanoMul : Fin 8 → Fin 8 → ℝ × Fin 8
  | 0, j => (1, j)
  | i, 0 => (1, i)
  | 1, 1 => (-1, 0) | 2, 2 => (-1, 0) | 3, 3 => (-1, 0) | 4, 4 => (-1, 0) | 5, 5 => (-1, 0) | 6, 6 => (-1, 0) | 7, 7 => (-1, 0)
  | 1, 2 => (1, 3) | 2, 1 => (-1, 3) | 2, 3 => (1, 1) | 3, 2 => (-1, 1) | 3, 1 => (1, 2) | 1, 3 => (-1, 2)
  | 1, 4 => (1, 5) | 4, 1 => (-1, 5) | 4, 5 => (1, 1) | 5, 4 => (-1, 1) | 5, 1 => (1, 4) | 1, 5 => (-1, 4)
  | 1, 7 => (1, 6) | 7, 1 => (-1, 6) | 7, 6 => (1, 1) | 6, 7 => (-1, 1) | 6, 1 => (1, 7) | 1, 6 => (-1, 7)
  | 2, 4 => (1, 6) | 4, 2 => (-1, 6) | 4, 6 => (1, 2) | 6, 4 => (-1, 2) | 6, 2 => (1, 4) | 2, 6 => (-1, 4)
  | 2, 5 => (1, 7) | 5, 2 => (-1, 7) | 5, 7 => (1, 2) | 7, 5 => (-1, 2) | 7, 2 => (1, 5) | 2, 7 => (-1, 5)
  | 3, 4 => (1, 7) | 4, 3 => (-1, 7) | 4, 7 => (1, 3) | 7, 4 => (-1, 3) | 7, 3 => (1, 4) | 3, 7 => (-1, 4)
  | 3, 6 => (1, 5) | 6, 3 => (-1, 5) | 6, 5 => (1, 3) | 5, 6 => (-1, 3) | 5, 3 => (1, 6) | 3, 5 => (-1, 6)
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
def Albert.add (X Y : Albert) : Albert := ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,fun i => X.x i+Y.x i,fun i => X.y i+Y.y i,fun i => X.z i+Y.z i⟩
def Albert.sub (X Y : Albert) : Albert := ⟨X.a-Y.a,X.b-Y.b,X.c-Y.c,fun i => X.x i-Y.x i,fun i => X.y i-Y.y i,fun i => X.z i-Y.z i⟩
def Albert.smul (r : ℝ) (X : Albert) : Albert := ⟨r*X.a,r*X.b,r*X.c,fun i => r*X.x i,fun i => r*X.y i,fun i => r*X.z i⟩
def jmul (X Y : Albert) : Albert where
  a := X.a * Y.a + odot X.z Y.z + odot X.y Y.y
  b := X.b * Y.b + odot X.z Y.z + odot X.x Y.x
  c := X.c * Y.c + odot X.y Y.y + odot X.x Y.x
  x := fun i => (1 / 2 : ℝ) * (omul (oconj X.z) (oconj Y.y) i + omul (oconj Y.z) (oconj X.y) i + (X.b + X.c) * Y.x i + (Y.b + Y.c) * X.x i)
  y := fun i => (1 / 2 : ℝ) * (omul (oconj X.x) (oconj Y.z) i + omul (oconj Y.x) (oconj X.z) i + (X.c + X.a) * Y.y i + (Y.c + Y.a) * X.y i)
  z := fun i => (1 / 2 : ℝ) * (omul (oconj X.y) (oconj Y.x) i + omul (oconj Y.y) (oconj X.x) i + (X.a + X.b) * Y.z i + (Y.a + Y.b) * X.z i)
def jtrace (X : Albert) : ℝ := X.a + X.b + X.c
def jdet (X : Albert) : ℝ := X.a * X.b * X.c + 2 * omul (omul X.z X.x) X.y 0 - X.a * odot X.x X.x - X.b * odot X.y X.y - X.c * odot X.z X.z
def jderiv (A B W : Albert) : Albert := Albert.sub (jmul A (jmul B W)) (jmul B (jmul A W))
abbrev V := EuclideanSpace ℝ (Fin 26)
noncomputable def toAlbert (v : V) : Albert where
  a := v 0 + v 1 / Real.sqrt 3
  b := -v 0 + v 1 / Real.sqrt 3
  c := -2 * v 1 / Real.sqrt 3
  x := fun i => v ⟨2 + i.val, by omega⟩
  y := fun i => v ⟨10 + i.val, by omega⟩
  z := fun i => v ⟨18 + i.val, by omega⟩
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 26 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by
    ext t
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by
    ext t
    simp [Finset.mul_sum, mul_left_comm]
noncomputable def eVec (i : Fin 26) : V := (EuclideanSpace.equiv (Fin 26) ℝ).symm (Pi.single i 1)
noncomputable def derivForm (A B : V) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (1 / 2 : ℝ) * jtrace (jmul (jderiv (toAlbert A) (toAlbert B) (toAlbert (eVec (t.1 0)))) (toAlbert (eVec (t.1 1))))
noncomputable def f4Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ { ω : Form 2 | ∃ A B : V, ω = derivForm A B }
noncomputable def Q2 : Submodule ℝ (Form 2) := f4Subspaceᗮ
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ f4Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
noncomputable def M3 (ξ : V) : Q3 →ₗ[ℝ] Q3 := (d2 ξ).comp (LinearMap.adjoint (d2 ξ))
noncomputable def evalTrialityPoly {E : Type*} [AddCommGroup E] [Module ℝ E] (q2 q3 : ℝ) (T : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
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
noncomputable def D3 (ξ : V) : Q3 →ₗ[ℝ] Q3 := evalTrialityPoly (‖ξ‖^2) (jdet (toAlbert ξ)) (M3 ξ)
theorem product_comm (X Y : Albert) : jmul X Y = jmul Y X := by
  have hd (x y : Octonion) : odot x y = odot y x := by simp only [odot, mul_comm]
  unfold jmul
  congr 1 <;> first | (funext i; ring) | (simp only [hd, mul_comm])
end
end F4InstantonComplex
