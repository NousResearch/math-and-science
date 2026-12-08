import Lemmas.LowRankCert
namespace E7Su8InstantonComplex.LowRankCert.Packed
def enc (b : ℤ) (r : Row) := (r.map (fun p => p.2*b^p.1)).sum
def wt (r : Row) := (r.map (fun p => |p.2|)).sum
def tail : Row → Row
| [] => []
| (0,_)::xs => tail xs
| (k+1,v)::xs => (k,v)::tail xs
lemma enc_step (b : ℤ) (r : Row) : enc b r = val r 0 + b*enc b (tail r) := by
  induction r with
  | nil => simp [enc,val,tail]
  | cons p r ih => obtain ⟨k,v⟩ := p; cases k <;> simp [enc,val,tail,pow_succ] at * <;> linarith only [ih]
lemma val_tail (r : Row) (i : ℕ) : val (tail r) i = val r (i+1) := by
  induction r with
  | nil => rfl
  | cons p r ih => obtain ⟨k,v⟩ := p; cases k <;> simp_all [tail,val]
lemma wt_tail (r : Row) : wt (tail r) ≤ wt r := by
  induction r with
  | nil => rfl
  | cons p r ih => obtain ⟨k,v⟩ := p; cases k <;> simp_all [tail,wt] <;> grind [abs_nonneg]
lemma abs_val_le (r : Row) (i : ℕ) : |val r i| ≤ wt r := by
  induction r with
  | nil => simp [val,wt]
  | cons p r ih =>
    change |(if p.1=i then p.2 else 0)+val r i| ≤ |p.2|+wt r
    exact (abs_add_le ..).trans (add_le_add (by by_cases h : p.1=i <;> simp [h]) ih)
theorem low_zero {b : ℤ} {r : Row} (hb : wt r < b) (n : ℕ) (hd : b^n ∣ enc b r) (i : ℕ) (hi : i < n) : val r i = 0 := by
  induction n generalizing r i with
  | zero => omega
  | succ n ih =>
    obtain ⟨c,hc⟩ := hd
    have eq := enc_step b r
    rw [hc,pow_succ] at eq
    have h0 : val r 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨b^n*c-enc b (tail r),by linear_combination -eq⟩ ((abs_val_le r 0).trans_lt hb)
    cases i with
    | zero => exact h0
    | succ i =>
      rw [← val_tail]; apply ih ((wt_tail r).trans_lt hb) _ i (by omega)
      refine ⟨c,?_⟩
      have hn : b ≠ 0 := by have := (abs_nonneg (val r 0)).trans (abs_val_le r 0); omega
      apply mul_left_cancel₀ hn; rw [h0,zero_add] at eq; linear_combination -eq
end E7Su8InstantonComplex.LowRankCert.Packed
