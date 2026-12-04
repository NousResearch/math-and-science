import Lemmas.CMSplitMass
open Real
namespace V7
lemma cmSplitWeight {p r : ℕ} {Y : ℝ} (hy : 0<Y) (hr : 0<r) (hrp : r≤p) : weight Y r ≤ 3*log p/Y := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hl := log_le_log hr' (by exact_mod_cast hrp : (r:ℝ)≤p)
  by_cases hh : |log ((r:ℝ)/Y)| < 1
  · have H := exp_lt_exp.mpr (abs_lt.mp hh).1
    rw [exp_log (by positivity),exp_neg] at H
    have H' := (lt_div_iff₀ hy).mp H
    have H'' : Y ≤ 3*(r:ℝ) := by
      have H1 := mul_lt_mul_of_pos_left H' (exp_pos 1)
      rw [←mul_assoc,mul_inv_cancel₀ (exp_pos 1).ne',one_mul] at H1
      linarith [mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) hr'.le]
    have ht : max 0 (1-|log ((r:ℝ)/Y)|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg (log ((r:ℝ)/Y))])
    apply le_trans (mul_le_of_le_one_right (div_nonneg (log_natCast_nonneg r) hr'.le) ht)
    apply (div_le_div_iff₀ hr' hy).mpr
    calc
      log r * Y ≤ log p * Y := mul_le_mul_of_nonneg_right hl hy.le
      _ ≤ log p*(3*(r:ℝ)) := mul_le_mul_of_nonneg_left H'' (log_natCast_nonneg p)
      _ = _ := by ring
  · have h : 1 - |log ((r:ℝ)/Y)| ≤ 0 := by linarith [not_lt.mp hh]
    simp [weight,max_eq_left h];positivity

theorem cmSplitPrimeRoot {d t : ℤ} {p r : ℕ} (hd : d=t^2-4*p) (hr : r.Prime) (ho : Odd r) (hj : jacobiSym d r ≠ -1) : ∃ a : ZMod r, a^2-(t:ZMod r)*a+p=0 := by
  have : Fact r.Prime := ⟨hr⟩
  have sq : IsSquare (d : ZMod r) := by by_contra hc;exact hj (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hc)
  obtain ⟨s,hs⟩ := sq
  have hr2 : 2<r := by have := hr.two_le;have := Nat.odd_iff.mp ho;omega
  have two : (2:ZMod r) ≠ 0 := by exact_mod_cast (show ¬r∣2 by intro hdv;have := Nat.le_of_dvd (by decide : 0<2) hdv;omega) |> (ZMod.natCast_eq_zero_iff 2 r).not.mpr
  rw [hd] at hs;push_cast at hs
  refine ⟨((t:ZMod r)+s)/2,?_⟩;field_simp [two];linear_combination -hs
end V7
