import Mathlib
namespace G2So4InstantonObstruction
noncomputable section
def so4Upper (g : Fin 6) (r c : Fin 8) : ℝ :=
  match g.val, r.val, c.val with
  | 0, 0, 5 => Real.sqrt 3
  | 0, 1, 4 => -Real.sqrt 3
  | 0, 2, 7 => Real.sqrt 3
  | 0, 3, 6 => -Real.sqrt 3
  | 0, 4, 7 => -2
  | 0, 5, 6 => -2
  | 1, 0, 4 => -Real.sqrt 3
  | 1, 1, 5 => -Real.sqrt 3
  | 1, 2, 6 => -Real.sqrt 3
  | 1, 3, 7 => -Real.sqrt 3
  | 1, 4, 6 => -2
  | 1, 5, 7 => 2
  | 2, 0, 1 => 3
  | 2, 2, 3 => 3
  | 2, 4, 5 => 1
  | 2, 6, 7 => 1
  | 3, 0, 3 => 1
  | 3, 1, 2 => -1
  | 3, 4, 7 => 1
  | 3, 5, 6 => -1
  | 4, 0, 2 => -1
  | 4, 1, 3 => -1
  | 4, 4, 6 => -1
  | 4, 5, 7 => -1
  | 5, 0, 1 => 1
  | 5, 2, 3 => -1
  | 5, 4, 5 => 1
  | 5, 6, 7 => -1
  | _, _, _ => 0
def so4Entry (g : Fin 6) (r c : Fin 8) : ℝ :=
  if r.val < c.val then so4Upper g r c else if c.val < r.val then -so4Upper g c r else 0
abbrev V := EuclideanSpace ℝ (Fin 8)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 8 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
    ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def so4Form (g : Fin 6) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => so4Entry g (t.1 0) (t.1 1)
noncomputable def so4Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range so4Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := so4Subspaceᗮ
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ so4Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
noncomputable def stdBasis (i : Fin 8) : V := (EuclideanSpace.equiv (Fin 8) ℝ).symm fun j => if j = i then 1 else 0
def matComm (g₁ g₂ : Fin 6) (r c : Fin 8) : ℝ := ∑ k : Fin 8, (so4Entry g₁ r k * so4Entry g₂ k c - so4Entry g₂ r k * so4Entry g₁ k c)
theorem stdBasis_ne_zero (i : Fin 8) : stdBasis i ≠ 0 := by
  intro h
  have h' := congrArg (fun x : V => x i) h
  simpa [stdBasis] using h'
end
end G2So4InstantonObstruction
