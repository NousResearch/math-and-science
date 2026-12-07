import Lemmas.SWBase
open scoped Classical
open SpectralWegner3Sqrt2
theorem swRayleighStrict {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hle : ∀ i, r*x i ≤ ∑ j : Fin n, if G.Adj i j then x j else 0) (hs : ∃ i, 0 < x i ∧ r*x i < ∑ j : Fin n, if G.Adj i j then x j else 0) : ¬ SpectralRadiusLe G r := by
  intro h
  obtain ⟨i,hi,hi'⟩ := hs
  have hlt : (∑ u, x u * (r*x u)) < ∑ u, x u * (∑ v : Fin n, if G.Adj u v then x v else 0) := Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hx j)) ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi' hi⟩
  have hl : (∑ u, x u * (r*x u)) = r * ∑ u, (x u)^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [hl] at hlt
  have hg := h x
  simp_rw [Finset.mul_sum, mul_ite, mul_zero] at hlt
  rw [Finset.mul_sum] at hg
  exact (not_lt_of_ge hg) hlt
