import Lemmas.Model
namespace E8E7Sp1InstantonComplex
private noncomputable def wedgeParam (k : ℕ) : V →ₗ[ℝ] (Form k →ₗ[ℝ] Form (k+1)) where
  toFun := wedge1
  map_add' x y := by ext u t; simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext u t; simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm]
theorem symbol_linear : SymbolLinear := by
  let proj (S : Submodule ℝ (Form 2)) := (S.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] S)
  exact ⟨(LinearMap.llcomp ℝ _ _ _ (proj Q2)).comp (wedgeParam 1), ((wedgeParam 2).compl₂ Q2.subtype).compr₂ (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3), ((wedgeParam 3).compl₂ Q3.subtype).compr₂ (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
end E8E7Sp1InstantonComplex
