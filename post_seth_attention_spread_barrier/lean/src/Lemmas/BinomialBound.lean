import Mathlib
theorem sb_choose_exp {n h : ℕ} (hh : 1 ≤ h) (hle : h ≤ n) : ((n.choose h : ℕ):ℝ) ≤ (Real.exp 1 * (n:ℝ)/(h:ℝ))^h := by
  have hpos : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let t : ℝ := h / (n:ℝ)
  have ht : 0 < t := div_pos hpos npos
  have hterm : t^h * (n.choose h:ℝ) ≤ (t+1)^n := by
    rw [add_pow]
    simpa using (Finset.single_le_sum (f := fun i => t^i*(1:ℝ)^(n-i)*(n.choose i:ℝ)) (fun i _ => by positivity) (show h ∈ Finset.range (n+1) by simp; omega))
  have hup : (t+1)^n ≤ Real.exp 1 ^ h := by
    calc (t+1)^n ≤ (Real.exp t)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
         _ = Real.exp 1 ^ h := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; dsimp [t]; field_simp
  calc ((n.choose h:ℕ):ℝ) ≤ Real.exp 1 ^ h / t^h := (le_div_iff₀ (pow_pos ht h)).2 (by rw [mul_comm]; exact hterm.trans hup)
       _ = (Real.exp 1 * (n:ℝ)/(h:ℝ))^h := by rw [← div_pow]; congr 1; dsimp [t]; field_simp
