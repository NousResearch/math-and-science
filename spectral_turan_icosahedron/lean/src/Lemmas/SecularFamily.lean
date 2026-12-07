import Lemmas.IcoBase
open scoped BigOperators
private theorem icoEnvelope (a q : ℕ) {t : ℝ} (ht : 0 < t) : (a:ℝ)/(t+a) ≤ (q:ℝ)/(t+q) + (t/((t+q)*(t+q+1)))*((a:ℝ)-q) := by
  have p : 0 < t+(a:ℝ) := by positivity
  have r : 0 < t+(q:ℝ) := by positivity
  have s : 0 < t+(q:ℝ)+1 := by positivity
  have h : 0 ≤ ((a:ℝ)-q)*((a:ℝ)-q-1) := by
    by_cases h : a ≤ q
    · have h' : (a:ℝ) ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (q:ℝ)+1 ≤ a := by exact_mod_cast (show q+1 ≤ a by omega)
      exact mul_nonneg (by linarith) (by linarith)
  field_simp [p.ne',r.ne',s.ne',p,r,s]
  nlinarith [mul_nonneg ht.le h]

theorem icoSecularFamily {ι : Type*} [Fintype ι] (a b : ι → ℕ) (hs : ∑ i, a i = ∑ i, b i) (q : ℕ) (hb : ∀ i, a i = b i ∨ b i = q ∨ b i = q+1) {t : ℝ} (ht : 0 < t) : ∑ i, (a i:ℝ)/(t+a i) ≤ ∑ i, (b i:ℝ)/(t+b i) := by
  let m := t/((t+(q:ℝ))*(t+q+1))
  have he (k : ℕ) (h : k = q ∨ k = q+1) : (k:ℝ)/(t+k) = (q:ℝ)/(t+q) + m*((k:ℝ)-q) := by
    rcases h with rfl | rfl
    · simp
    · dsimp [m]; push_cast; field_simp [show 0 < t+(q:ℝ) by positivity, show 0 < t+((q:ℝ)+1) by positivity, show 0 < t+(q:ℝ)+1 by positivity]; ring
  have hpt (i : ι) : (a i:ℝ)/(t+a i) ≤ (b i:ℝ)/(t+b i) + m*((a i:ℝ)-b i) := by
    rcases hb i with h | h
    · simp [h]
    · rw [he _ h]; linarith only [icoEnvelope (a i) q ht]
  have hsum : ∑ i, (a i:ℝ) = ∑ i, (b i:ℝ) := by exact_mod_cast hs
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self, mul_zero, add_zero] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
