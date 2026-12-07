import Lemmas.IcoBase

theorem icoSaturation {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℝ) (j : Fin n) (γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) (h : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1+t) (h₂ : ∀ i ∈ S, i ≠ j → u i ≤ 1-γ) : (∑ i ∈ S, (u i)^2) ≤ (1-γ)*(∑ i ∈ S, u i) + (γ+t)*(1+t) := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ((1-γ)*u i + if i = j then (γ+t)*(1+t) else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hu, htop⟩ := h i hi
      split_ifs with hij
      · nlinarith [mul_nonneg hu (sub_nonneg.mpr htop), mul_nonneg (add_nonneg hγ ht) (sub_nonneg.mpr htop)]
      · nlinarith [mul_nonneg hu (sub_nonneg.mpr (h₂ i hi hij))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add_right
      by_cases hj : j ∈ S <;> simp [hj] <;> positivity
