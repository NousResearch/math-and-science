import Lemmas.SWBase

private theorem swSepCert {z s r t : ℝ} {g : ℕ}
    (hz : 0 ≤ z) (ht : 0 < t) (ht2 : z ^ 2 - 4 < t ^ 2)
    (hs : s ^ 2 ≤ z ^ 2 - 4) (hr : 0 ≤ r)
    (hp : ((z-s)/2)^g ≤ 1)
    (hc : r * (1+((z-s)/2)^g) < s * (1-((z-s)/2)^g)) :
    Real.sqrt (z^2-4) < t ∧
      r * (1+(swRoot z)^g) < Real.sqrt (z^2-4) * (1-(swRoot z)^g) := by
  have hlow := Real.le_sqrt_of_sq_le hs
  have hhigh : Real.sqrt (z^2-4) ≤ z := (Real.sqrt_le_left hz).2 (by linarith)
  have hq : 0 ≤ swRoot z := by unfold swRoot; linarith
  have hqu : swRoot z ≤ (z-s)/2 := by unfold swRoot; linarith
  have hpow := pow_le_pow_left₀ hq hqu g
  refine ⟨(Real.sqrt_lt' ht).2 ht2, ?_⟩
  calc
    r * (1+(swRoot z)^g) ≤ r * (1+((z-s)/2)^g) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) hr
    _ < s * (1-((z-s)/2)^g) := hc
    _ ≤ Real.sqrt (z^2-4) * (1-(swRoot z)^g) :=
      mul_le_mul hlow (sub_le_sub_left hpow 1) (sub_nonneg.mpr hp) (Real.sqrt_nonneg _)

theorem swSeparatorArithmetic (B h g : ℕ) (hb : 2 ≤ B ∧ B ≤ 4) (he : (h,g) ∈ swPairs B) : Real.sqrt ((swZ B)^2-4) < swResp (swZ B) B ∧ swResp (swZ B) h * (1+(swRoot (swZ B))^g) < Real.sqrt ((swZ B)^2-4) * (1-(swRoot (swZ B))^g) := by
  rcases (show B = 2 ∨ B = 3 ∨ B = 4 by omega) with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ : h = 1 ∧ g = 7 := by simpa [swPairs] using he
    apply swSepCert (s := 613566622/1000000000) <;> norm_num [swZ, swResp]
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (h = 1 ∧ g = 6) ∨ (h = 2 ∧ g = 10) := by simpa [swPairs] using he
    all_goals apply swSepCert (s := 662273538/1000000000) <;> norm_num [swZ, swResp]
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (h = 1 ∧ g = 5) ∨ (h = 2 ∧ g = 9) := by simpa [swPairs] using he
    all_goals apply swSepCert (s := 687913512/1000000000) <;> norm_num [swZ, swResp]
