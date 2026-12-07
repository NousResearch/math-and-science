import Mathlib

theorem srCountContradiction {q T : ℕ} (hq : 8 ≤ q) (hu : T ≤ 2*(q-1)*(q-2)) (hl : if Even q then (q+1)*(q-2)^2 ≤ 2*T else (q+1)*(q-1)*(q-3) ≤ 4*T) : False := by
  split at hl
  · have hh := le_trans hl (Nat.mul_le_mul_left 2 hu)
    obtain ⟨k, rfl⟩ : ∃ k, q = k+8 := ⟨q-8, by omega⟩
    rw [show k+8-1 = k+7 by omega, show k+8-2 = k+6 by omega] at hh
    ring_nf at hh
    omega
  · rename_i ho
    have h9 : 9 ≤ q := by
      by_contra! hlt
      have he : q = 8 := by omega
      exact ho (he ▸ (by decide : Even 8))
    have hh := le_trans hl (Nat.mul_le_mul_left 4 hu)
    obtain ⟨k, rfl⟩ : ∃ k, q = k+9 := ⟨q-9, by omega⟩
    rw [show k+9-1 = k+8 by omega, show k+9-2 = k+7 by omega, show k+9-3 = k+6 by omega] at hh
    ring_nf at hh
    omega
