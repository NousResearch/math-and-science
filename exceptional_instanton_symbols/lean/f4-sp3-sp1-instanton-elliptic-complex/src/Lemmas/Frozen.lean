import Lemmas.Literal
namespace F4Sp3Sp1InstantonComplex
theorem wedge_linear {k : ℕ} : ∃ T : V →ₗ[ℝ] (Form k →ₗ[ℝ] Form (k+1)), ∀ ξ, T ξ = wedge1 ξ := by
  refine ⟨{ toFun := fun x => wedge1 x, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y; ext a t; simp [wedge1, add_mul, mul_add, Finset.sum_add_distrib]
  · intro r x; ext a t; simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm]
end F4Sp3Sp1InstantonComplex
