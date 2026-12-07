import Lemmas.CoarseScores
open scoped Classical
private theorem clpos {n} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (k) (S : Finset (Fin n)) : 0 ≤ icoWeightClique G x k S := by
  induction k generalizing S with
  | zero => exact zero_le_one
  | succ k ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (ih _)
theorem icoFurediPivot {n r : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx : ∀ v, 0 ≤ x v) (S : Finset (Fin n)) (hM : icoMass x S ≤ 1) (η : ℝ) (hη : 0 < η) : (icoMass x S ≤ icoWeightClique G x (r+1) S / η) ∨ ∃ v ∈ S, icoWeightClique G x r (S.filter (G.Adj v)) ≤ η ∧ (∑ w ∈ S, x w * max 0 (icoMass x (S.filter (G.Adj w)) - icoMass x (S.filter (G.Adj v)))) ≤ icoWeightClique G x (r+1) S / η := by
  let k i := icoWeightClique G x r (S.filter (G.Adj i))
  let d i := icoMass x (S.filter (G.Adj i))
  have d0 i : 0 ≤ d i := Finset.sum_nonneg fun j _ => hx j
  have d1 i : d i ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hx j).trans hM
  let T := S.filter fun i => k i ≤ η
  by_cases H : T.Nonempty
  · obtain ⟨v,hv,hm⟩ := T.exists_max_image d H
    obtain ⟨vs,vk⟩ := Finset.mem_filter.mp hv
    refine Or.inr ⟨v,vs,vk,(le_div_iff₀ hη).2 ?_⟩
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i hi
    change x i * max 0 (d i - d v) * η ≤ x i * k i
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (hx i)
    by_cases ki : k i ≤ η
    · rw [max_eq_left (sub_nonpos.mpr (hm i (Finset.mem_filter.mpr ⟨hi,ki⟩))),zero_mul]; exact clpos G x hx r _
    · have h1 : max 0 (d i - d v) ≤ 1 := max_le (by norm_num) (by linarith [d1 i,d0 v])
      exact (mul_le_of_le_one_left hη.le h1).trans (le_of_not_ge ki)
  · apply Or.inl; apply (le_div_iff₀ hη).2; unfold icoMass; rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i hi
    have no : ¬ k i ≤ η := fun hh => H ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
    exact mul_le_mul_of_nonneg_left (le_of_not_ge no) (hx i)
