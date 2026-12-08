import Mathlib

theorem E8So16InstantonComplex.factor_rank {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin m) (Fin r) ℂ) (R : Matrix (Fin r) (Fin n) ℂ) (J : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin n) (Fin r) ℂ) (ha : A = L * R) (hl : J * L = 1) (hr : R * K = 1) : A.rank = r := by
  have h : J * (A * K) = 1 := by rw [ha, Matrix.mul_assoc, hr, Matrix.mul_one, hl]
  apply Nat.le_antisymm
  · rw [ha]
    simpa using (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · have hh := (Matrix.rank_mul_le_right J (A * K)).trans (Matrix.rank_mul_le_left A K)
    simpa [h, Matrix.rank_one] using hh
