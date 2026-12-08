import Lemmas.Fibers
import Lemmas.ProductModes
theorem sb_correlation {m : ℕ} (ψ : SBCube m → ℝ) (S : Matrix (SBRow m) (SBCol m) ℝ) (hn : (∑ x, |ψ x|)=1) (hp : 7/17 ≤ ψ (fun _ => false)) (hs : ∀ u v, 0 ≤ S u v) (hy : ∀ u v, sbBits u v = (fun _ => false) → 1 ≤ S u v) (hno : ∀ u v, sbBits u v ≠ (fun _ => false) → S u v ≤ 1/4) : 1/4 ≤ ∑ u, ∑ v, S u v * sbLift ψ u v := by
  classical
  let z : SBCube m := fun _ => false
  have hp0 : 0 ≤ ψ z := by dsimp [z]; linarith
  let f : SBCube m → ℝ := fun x => (if x=z then 5*ψ z/4 else 0) - |ψ x|/4
  have hf : (∑ x, f x) = 5*ψ z/4-1/4 := by simp [f, Finset.sum_sub_distrib, ← Finset.sum_div, hn]
  have hpoint (u : SBRow m) (v : SBCol m) : f (sbBits u v) ≤ S u v * ψ (sbBits u v) := by
    by_cases hz : sbBits u v=z
    · have h := mul_le_mul_of_nonneg_right (hy u v hz) hp0
      simp only [f, hz, if_true, abs_of_nonneg hp0, one_mul] at *; linarith
    · simp only [f, if_neg hz, zero_sub]
      rcases le_total 0 (ψ (sbBits u v)) with h | h
      · have := mul_nonneg (hs u v) h; rw [abs_of_nonneg h]; linarith
      · have := mul_le_mul_of_nonpos_right (hno u v hz) h
        rw [abs_of_nonpos h]; linarith
  have hsum : ∑ u, ∑ v, f (sbBits u v) ≤ ∑ u, ∑ v, S u v*ψ (sbBits u v) := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
  rw [sb_fibers, hf] at hsum
  simp only [sbLift, ← mul_div_assoc, ← Finset.sum_div]
  apply (le_div_iff₀ (by positivity : 0<(12:ℝ)^m)).2
  calc 1/4*(12:ℝ)^m ≤ (12:ℝ)^m*(5*ψ z/4-1/4) := by rw [mul_comm]; apply mul_le_mul_of_nonneg_left _ (by positivity); dsimp [z]; linarith
       _ ≤ _ := hsum
