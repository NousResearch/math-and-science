import Mathlib

theorem V7.floorResidue (k p m M : ℕ) (hM : 0 < M) : (k*(p*m)/M)%p = (p*((k*m)%M)/M)%p := by
  have he : k*(p*m) = p*((k*m)%M) + M*(p*((k*m)/M)) := calc
    k*(p*m) = p*(k*m) := by ac_rfl
    _ = p*(((k*m)%M)+M*((k*m)/M)) := congrArg (p * ·) (Nat.mod_add_div _ _).symm
    _ = _ := by ring
  rw [he, Nat.add_mul_div_left _ _ hM, Nat.add_mul_mod_self_left]
