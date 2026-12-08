import Lemmas.PackedDigitsRank
namespace E7Su8InstantonComplex.LowRankCert.Packed
lemma high_div {b : ℤ} {r : Row} (n : ℕ) (h : ∀ i < n, val r i = 0) : b^n ∣ enc b r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [enc_step,h 0 (Nat.zero_lt_succ _),zero_add,pow_succ']
    exact mul_dvd_mul_left _ (ih (fun i hi => val_tail r i ▸ h _ (Nat.succ_lt_succ hi)))
lemma diag_nonzero {b : ℤ} {r : Row} (hb : wt r < b) (k : ℕ) (hd : b^k ∣ enc b r) (hn : ¬ b^(k+1) ∣ enc b r) : val r k ≠ 0 := by
  intro h; apply hn; apply high_div; intro i hi; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl; exact low_zero hb k hd i hi; exact h
def lin (a : ℤ) (r : Row) (b : ℤ) (s : Row) : Row := (r.map (fun p => (p.1,a*p.2))) ++ (s.map (fun p => (p.1,b*p.2)))
lemma enc_lin (a b t : ℤ) (r s : Row) : enc t (lin a r b s) = a*enc t r+b*enc t s := by simp [enc,lin,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]
lemma wt_lin (a b : ℤ) (r s : Row) : wt (lin a r b s) = |a| * wt r + |b| * wt s := by simp [wt,lin,List.map_map,Function.comp_def,abs_mul,List.sum_map_mul_left]
lemma vec_lin (a b : ℤ) (r s : Row) : vec (lin a r b s) = (a:ℂ) • vec r + (b:ℂ) • vec s := by
  funext k
  have hh (a : ℤ) (r : Row) : val (r.map (fun p => (p.1,a*p.2))) k = a*val r k := by
    induction r with
    | nil => simp [val]
    | cons p r ih => simp only [val,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; split <;> ring
  change ((val _ k:ℤ):ℂ) = _
  have hap (r s : Row) : val (r++s) k = val r k+val s k := by simp [val]
  simp [lin,hap,hh,vec,smul_eq_mul]
end E7Su8InstantonComplex.LowRankCert.Packed
