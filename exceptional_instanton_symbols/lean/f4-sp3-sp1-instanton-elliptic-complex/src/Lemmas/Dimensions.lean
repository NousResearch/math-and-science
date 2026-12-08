import Lemmas.CoordDims
import Lemmas.RealTwoDims
import Lemmas.SplitDimensions
import Lemmas.SplitSp3Three
import Lemmas.SplitAllThree
namespace F4Sp3Sp1InstantonComplex
theorem numeric_dims : Module.finrank ℝ sp3Subspace = 21 ∧ Module.finrank ℝ sp3sp1Subspace = 24 ∧ Module.finrank ℝ Q2 = 354 ∧ Module.finrank ℝ W3_sp3 = 588 ∧ Module.finrank ℝ W3 = 644 ∧ Module.finrank ℝ Q3 = 2632 := by
  obtain ⟨ds, da, dq⟩ := real_two_dims
  obtain ⟨_, _, hs, ha⟩ := split_dimensions
  have hw := ha.trans split_all_three
  have h := W3.finrank_add_finrank_orthogonal
  change Module.finrank ℝ W3 + Module.finrank ℝ Q3 = _ at h
  rw [hw, form_dimensions] at h
  norm_num [Nat.choose] at h
  exact ⟨ds, da, dq, hs.trans split_sp3_three, hw, by omega⟩
end F4Sp3Sp1InstantonComplex
