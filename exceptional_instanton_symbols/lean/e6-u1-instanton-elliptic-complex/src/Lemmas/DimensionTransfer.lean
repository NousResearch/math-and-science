import Lemmas.Frozen
namespace E6InstantonComplex

theorem wedgeSpace_mono : W3_e6 ≤ W3 := by
  apply Submodule.span_mono
  rintro η ⟨ξ, ω, hω, rfl⟩
  exact ⟨ξ, ω, (show e6Subspace ≤ e6u1Subspace from le_sup_left) hω, rfl⟩

theorem dimensionTransfer (h2 : Module.finrank ℝ e6u1Subspace = 79) (hr : Module.finrank ℝ W3_e6 = 4212) (h3 : Module.finrank ℝ W3 = 4212) (hF : ∀ k, Module.finrank ℝ (Form k) = Nat.choose 54 k) : Module.finrank ℝ Q2 = 1352 ∧ W3_e6 = W3 ∧ Module.finrank ℝ Q3 = 20592 := by
  have hQ₂ := e6u1Subspace.finrank_add_finrank_orthogonal
  have hQ₃ := W3.finrank_add_finrank_orthogonal
  rw [h2, hF 2] at hQ₂
  rw [h3, hF 3] at hQ₃
  norm_num [Nat.choose_two_right, Nat.choose_succ_succ] at hQ₂ hQ₃
  exact ⟨by change Module.finrank ℝ e6u1Subspaceᗮ = 1352; omega, Submodule.eq_of_le_of_finrank_eq wedgeSpace_mono (hr.trans h3.symm), by change Module.finrank ℝ W3ᗮ = 20592; omega⟩
end E6InstantonComplex
