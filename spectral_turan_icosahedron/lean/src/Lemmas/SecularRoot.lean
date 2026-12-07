import Mathlib

theorem icoSecularRoot (b : Fin 5 → ℕ) (h0 : b 0 = 1) (h1 : b 1 = 1) : ∃ t : ℝ, 0 < t ∧ (∑ i, (b i:ℝ)/(t+b i)) = 1 := by
  let B : ℝ := 1 + ∑ i, (b i:ℝ)
  let F (t : ℝ) := ∑ i, (b i:ℝ)/(t+b i)
  have hs : 0 ≤ ∑ i, (b i:ℝ) := by positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hlow : 1 ≤ F 1 := by
    dsimp [F]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one,h0,h1,Nat.cast_one]
    have hp : 0 ≤ ∑ i : Fin 3, (b i.succ.succ:ℝ)/(1+b i.succ.succ) := by positivity
    linarith
  have hupp : F B ≤ 1 := calc
    _ ≤ ∑ i, (b i:ℝ)/B := Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by have := Nat.cast_nonneg (α:=ℝ) (b i); linarith))
    _ ≤ 1 := by rw [← Finset.sum_div]; apply (div_le_iff₀ (show 0 < B by linarith)).mpr; dsimp [B]; linarith
  have hcont : ContinuousOn F (Set.Icc 1 B) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_const.div (continuousOn_id.add continuousOn_const)
    intro x hx
    have hx' := hx.1
    have := Nat.cast_nonneg (α:=ℝ) (b i)
    dsimp; linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hB hcont (show 1 ∈ Set.Icc (F B) (F 1) from ⟨hupp,hlow⟩)
  exact ⟨t, lt_of_lt_of_le zero_lt_one ht.1, he⟩
