import Lemmas.TraceMoment
import Lemmas.LambertCoordinate

open Polynomial

private theorem trace_power_sum {p : ℕ} [Fact p.Prime] {i : ℕ}
    (hi : i < 2 * (p - 1)) :
    ∑ x : ZMod p, x ^ i = if i = p - 1 then -1 else 0 := by
  classical
  by_cases h0 : i = 0
  · subst i
    have h : (0 : ℕ) ≠ p - 1 := by omega
    simp [h, ZMod.card]
  have hdiv : p - 1 ∣ i ↔ i = p - 1 :=
    ⟨fun h => Nat.eq_of_dvd_of_lt_two_mul h0 h hi, fun h => h ▸ dvd_rfl⟩
  calc
    ∑ x : ZMod p, x ^ i = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ i := by
      symm
      apply Finset.sum_bij_ne_zero (fun (u : (ZMod p)ˣ) _ _ => (u : ZMod p))
      · intros; simp
      · intro u _ _ v _ _ huv; exact Units.ext huv
      · intro x _ hx
        have hx' : x ≠ 0 := by rintro rfl; exact hx (zero_pow h0)
        exact ⟨Units.mk0 x hx', Finset.mem_univ _, hx, rfl⟩
      · intros; rfl
    _ = _ := by simp only [FiniteField.sum_pow_units, ZMod.card, hdiv]

private theorem trace_sum_eval {p : ℕ} [Fact p.Prime] (_hp : 2 < p)
    (P : Polynomial (ZMod p)) (hP : P.natDegree < 2 * (p - 1)) :
    ∑ x : ZMod p, P.eval x = - P.coeff (p - 1) := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [trace_power_sum (show p - 1 < 2 * (p - 1) by omega)]
    simp
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    rw [trace_power_sum (show j < 2 * (p - 1) by omega)]
    simp [hne]
  · intro hnot
    have hlt : P.natDegree < p - 1 := by
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

theorem V7.traceCoefficient (p : ℕ) [Fact p.Prime] (hp : 2 < p) (A B : ZMod p) :
    (V7.traceZ p A B : ZMod p) = V7.hasse p A B := by
  classical
  let f : Polynomial (ZMod p) := X^3 + C A * X + C B
  let P := f ^ ((p - 1) / 2)
  have hf : f.natDegree ≤ 3 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_C_mul_le A X).trans (by simp)
    · simp
  have hP : P.natDegree < 2 * (p - 1) := by
    have h := (Polynomial.natDegree_pow_le (p := f) (n := (p - 1) / 2)).trans (Nat.mul_le_mul_left _ hf)
    dsimp only [P]
    omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hhalf : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  change (↑(-∑ x : ZMod p, quadraticChar (ZMod p) (x^3 + A*x + B)) : ZMod p) = P.coeff (p-1)
  rw [Int.cast_neg, Int.cast_sum]
  have he (x : ZMod p) : (quadraticChar (ZMod p) (x^3 + A*x + B) : ZMod p) = P.eval x := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card, hhalf]
    simp [P, f]
  simp_rw [he]
  rw [trace_sum_eval hp P hP, neg_neg]
