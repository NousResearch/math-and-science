import Lemmas.IcoBase

theorem icoProbProduct {a b c : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) : a+b+c-2 ≤ a*b*c := by
  have hab : a*b ≤ 1 := by simpa using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 1)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2), mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc.2)]
