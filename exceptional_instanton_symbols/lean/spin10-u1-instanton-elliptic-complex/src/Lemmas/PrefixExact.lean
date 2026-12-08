import Lemmas.FrozenForms
namespace Spin10InstantonComplex
theorem prefix_squeeze (x : V) (hc : ChainAt x) (hr : RankAt x) (h₀ : Module.finrank ℝ (Form 0) = 1) (h₁ : Module.finrank ℝ (Form 1) = 32) (h₂ : Module.finrank ℝ Q2 = 450) (h₃ : Module.finrank ℝ Q3 = 3520) : PrefixAt x := by
  obtain ⟨c₁,c₂,c₃⟩ := hc
  obtain ⟨r₀,r₁,r₂,r₃⟩ := hr
  have n₀ := (d0 x).finrank_range_add_finrank_ker
  have n₁ := (d1 x).finrank_range_add_finrank_ker
  have n₂ := (d2 x).finrank_range_add_finrank_ker
  have n₃ := (fourth x).finrank_range_add_finrank_ker
  refine ⟨?_,(Submodule.eq_of_le_of_finrank_le c₁ (by omega)).symm,(Submodule.eq_of_le_of_finrank_le c₂ (by omega)).symm,(Submodule.eq_of_le_of_finrank_le c₃ (by omega)).symm⟩
  exact (Submodule.eq_of_le_of_finrank_le bot_le (by simpa using (show Module.finrank ℝ (LinearMap.ker (d0 x)) ≤ 0 by omega))).symm
end Spin10InstantonComplex
