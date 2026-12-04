import Mathlib
namespace V7
theorem fiberCard {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ho : ringChar F ≠ 2) (s : F) (hs : s ≠ 0) (hq : IsSquare s) (G : Finset F) (c : F) : ((Finset.univ.filter (fun u : F => s*u^2-c ∈ G)).card : ℤ) = (G.card : ℤ)+∑ b ∈ G, quadraticChar F (b+c) := by
  classical
  have E (b : F) : ((Finset.univ.filter (fun u : F => s*u^2-c=b)).card : ℤ) = quadraticChar F (b+c)+1 := by
    have he (u : F) : s*u^2-c=b ↔ u^2=(b+c)/s := by rw [eq_div_iff hs]; constructor <;> intro H <;> linear_combination H
    have q := quadraticChar_card_sqrts ho ((b+c)/s)
    have hset : Finset.univ.filter (fun u : F => s*u^2-c=b) = {u : F | u^2 = (b+c)/s}.toFinset := by ext u; simp [he]
    rw [hset, q]
    have H : quadraticChar F s = 1 := (quadraticChar_one_iff_isSquare hs).mpr hq
    have hmul : quadraticChar F (((b+c)/s)*s) = quadraticChar F ((b+c)/s) * quadraticChar F s := map_mul _ _ _
    rw [div_mul_cancel₀ _ hs, H, mul_one] at hmul
    rw [hmul]
  have q := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset F) G (fun u => s*u^2-c)
  rw [← q, Nat.cast_sum]
  simp_rw [E]
  rw [Finset.sum_add_distrib]; simp [add_comm]
end V7
