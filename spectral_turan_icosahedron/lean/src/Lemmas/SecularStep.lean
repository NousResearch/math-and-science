import Lemmas.IcoBase

theorem icoSecularStep {a b t : ℝ} (ha : 0 ≤ a) (hb : a+2 ≤ b) (ht : 0 < t) : a/(t+a) + b/(t+b) < (a+1)/(t+(a+1)) + (b-1)/(t+(b-1)) := by
  have p : 0 < t+a := by linarith
  have q : 0 < t+(a+1) := by linarith
  have r : 0 < t+(b-1) := by linarith
  have s : 0 < t+b := by linarith
  have A : (a+1)/(t+(a+1)) - a/(t+a) = t/((t+a)*(t+(a+1))) := by
    field_simp [p.ne',q.ne']; ring
  have B : b/(t+b) - (b-1)/(t+(b-1)) = t/((t+(b-1))*(t+b)) := by
    field_simp [r.ne',s.ne']; ring
  have h := div_lt_div_of_pos_left ht (mul_pos p q) (mul_lt_mul_of_pos_left (show t+(a+1) < t+b by linarith) p |>.trans_le (mul_le_mul_of_nonneg_right (show t+a ≤ t+(b-1) by linarith) s.le))
  linarith
