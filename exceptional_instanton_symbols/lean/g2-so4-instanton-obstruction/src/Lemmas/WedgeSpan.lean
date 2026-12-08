import Lemmas.Data
namespace G2So4InstantonObstruction
noncomputable section
open Submodule
abbrev wcol (p : Fin 8 × Fin 6) : Form 3 := wedge1 (stdBasis p.1) (so4Form p.2)
private def wedgeLeft (ω : Form 2) : V →ₗ[ℝ] Form 3 where
  toFun ξ := wedge1 ξ ω
  map_add' x y := by ext t; simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext t; simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm]
private theorem std_span : span ℝ (Set.range stdBasis) = ⊤ := by
  have h : stdBasis = (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis := by
    funext i; ext j; simp [stdBasis, EuclideanSpace.basisFun_apply, eq_comm]
  rw [h]; exact Module.Basis.span_eq _
theorem wedgeFiniteSpan : W3 = span ℝ (Set.range wcol) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro z ⟨x, y, hy, rfl⟩
    let S := span ℝ (Set.range wcol)
    have hb (i : Fin 8) : so4Subspace ≤ S.comap (wedge1 (stdBasis i)) := by
      apply span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact subset_span ⟨(i,g), rfl⟩
    have ha : span ℝ (Set.range stdBasis) ≤ S.comap (wedgeLeft y) := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hb i hy
    rw [std_span] at ha
    exact ha (Submodule.mem_top : x ∈ ⊤)
  · apply span_le.mpr
    rintro _ ⟨⟨i,g⟩, rfl⟩
    exact subset_span ⟨stdBasis i, so4Form g, subset_span ⟨g,rfl⟩, rfl⟩
end
end G2So4InstantonObstruction
