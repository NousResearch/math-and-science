import Lemmas.Tuples
import Lemmas.Injective
import Lemmas.Chain
namespace E6Sp4InstantonComplex
theorem forward_of_bounds (dims : Module.finrank ℝ Q2 = 825 ∧ Module.finrank ℝ Q3 = 10010) (bounds : ∀ x : V, x ≠ 0 → 41 ≤ Module.finrank ℝ (d1 x).range ∧ 784 ≤ Module.finrank ℝ (d2 x).range ∧ 9226 ≤ Module.finrank ℝ (d3 x).range) : Forward := by
  intro x hx
  obtain ⟨a,b,c⟩ := bounds x hx
  obtain ⟨h0,h1,h2⟩ := chain_zero x
  obtain ⟨n2,n3⟩ := dims
  have r0 := (d0 x).finrank_range_add_finrank_ker
  have r1 := (d1 x).finrank_range_add_finrank_ker
  have r2 := (d2 x).finrank_range_add_finrank_ker
  have r3 := (d3 x).finrank_range_add_finrank_ker
  rw [d0_injective x hx,finrank_bot,form_dims] at r0
  rw [form_dims] at r1
  norm_num [Nat.choose] at r0 r1
  exact ⟨d0_injective x hx,(Submodule.eq_of_le_of_finrank_le h0 (by omega)).symm,(Submodule.eq_of_le_of_finrank_le h1 (by omega)).symm,(Submodule.eq_of_le_of_finrank_le h2 (by omega)).symm⟩
end E6Sp4InstantonComplex
