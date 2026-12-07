import Mathlib
open scoped Classical BigOperators
private theorem icoBoxCollision_count (n k : ℕ) : n * n^k ≤ n * n.descFactorial k + k.choose 2 * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right n ih
    have hl := Nat.mul_le_mul_right (n.descFactorial k) (show n ≤ (n-k)+k by omega)
    have hm := Nat.mul_le_mul_left k (Nat.descFactorial_le_pow n k)
    have hh : n * n.descFactorial k ≤ (n-k) * n.descFactorial k + k * n^k := by nlinarith only [hl, hm]
    have ht := Nat.mul_le_mul_left n hh
    rw [Nat.descFactorial_succ, Nat.choose_succ_succ', Nat.choose_one_right, pow_succ]
    nlinarith only [h, ht]
theorem icoBoxCollision {A V : Type*} [Fintype A] [Fintype V] (hA : Fintype.card A = 12) : (𝔼 f : A → V, if ¬ Function.Injective f then (1:ℝ) else 0) ≤ 66/(Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  have h := icoBoxCollision_count n 12
  have hi := Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding A V)
  rw [Fintype.card_embedding_eq, hA] at hi
  have hle := Nat.descFactorial_le_pow n 12
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_subtype_compl, hi, Finset.card_univ, Fintype.card_fun, hA]
  change ((n^12 - n.descFactorial 12 : ℕ):ℝ) / ↑(n^12) ≤ 66/(n:ℝ)
  rcases Nat.eq_zero_or_pos n with hz | hp
  · simp [hz]
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  have hpn : (0:ℝ) < ↑(n^12) := by positivity
  apply (div_le_div_iff₀ hpn hp').mpr
  rw [Nat.cast_sub hle]
  rw [show (12:ℕ).choose 2 = 66 by decide] at h
  have hh : (n:ℝ) * ↑(n^12) ≤ (n:ℝ) * ↑(n.descFactorial 12) + 66 * ↑(n^12) := by exact_mod_cast h
  linarith
