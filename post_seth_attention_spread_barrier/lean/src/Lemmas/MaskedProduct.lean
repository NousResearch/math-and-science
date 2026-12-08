import Mathlib
theorem sb_masked_product {m : ℕ} {A : Type} [Fintype A] (s : A → Prop) [DecidablePred s] (t : Fin m → A → ℝ) (F : Finset (Fin m) → ℝ) : (∑ I : Finset (Fin m), F I * ∏ j, (∑ a : A, if (j ∈ I ↔ s a) then t j a else 0)) = ∑ a : Fin m → A, F (Finset.univ.filter (fun j => s (a j))) * ∏ j, t j (a j) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.mul_sum, Finset.prod_ite_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  have he (I : Finset (Fin m)) : (∀ j ∈ (Finset.univ : Finset (Fin m)), j ∈ I ↔ s (a j)) ↔ I = Finset.univ.filter (fun j => s (a j)) := by
    simp only [Finset.mem_univ, forall_const]; constructor
    · intro H; ext j; simp [H]
    · rintro rfl; simp
  simp_rw [he, mul_ite, mul_zero]; simp
