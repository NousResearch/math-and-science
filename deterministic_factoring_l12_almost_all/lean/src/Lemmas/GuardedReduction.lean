import Lemmas.ChartHit
namespace V7
/-- A nonzero projection excludes full-gcd abandonment. Unit success gives true inverses in every prime fibre. -/
theorem guardedReduction {N r : ℕ} (hN : 0 < N) (hr : r ∣ N) (x : ZMod N)
    (hx : ZMod.castHom hr (ZMod r) x ≠ 0) :
    let g : Except ℕ (ZMod N) := if N.gcd x.val = 1 then .ok x⁻¹ else .error (if N.gcd x.val < N then N.gcd x.val else 0)
    (∃ d, g = .error d ∧ 1 < d ∧ d < N ∧ d ∣ N) ∨
    (∃ y, g = .ok y ∧ x*y=1 ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p ∣ N),
      ZMod.castHom hp (ZMod p) x ≠ 0 ∧ ZMod.castHom hp (ZMod p) y = (ZMod.castHom hp (ZMod p) x)⁻¹) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  dsimp only
  by_cases hg : N.gcd x.val = 1
  · simp only [hg,ite_true]
    right
    have hu : IsUnit x := by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]; exact Nat.Coprime.symm hg
    have hi := ZMod.mul_inv_of_unit x hu
    refine ⟨x⁻¹,rfl,hi,?_⟩
    intro p _ hp
    have eq := congrArg (ZMod.castHom hp (ZMod p)) hi
    rw [map_mul, map_one] at eq
    exact ⟨left_ne_zero_of_mul_eq_one eq, eq_inv_of_mul_eq_one_left (by rwa [mul_comm])⟩
  · have hx0 : x ≠ 0 := by intro e; exact hx (e ▸ map_zero _)
    have hval : x.val ≠ 0 := by simpa using hx0
    have hlt : N.gcd x.val < N := (Nat.gcd_le_right _ (Nat.pos_of_ne_zero hval)).trans_lt (ZMod.val_lt x)
    have hpos := Nat.gcd_pos_of_pos_left x.val hN
    exact Or.inl ⟨_,by simp [hg,hlt],by omega,hlt,Nat.gcd_dvd_left ..⟩
end V7
