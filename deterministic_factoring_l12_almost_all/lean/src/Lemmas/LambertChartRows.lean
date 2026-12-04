import Lemmas.LambertChartCoordinates
open PowerSeries
namespace V7.Lambert
noncomputable section
def rowF (n j:ℕ) : ℂ := if n=0 then (if j=0 then 1/12 else (j:ℂ)) else if j=n then -2*(↑(∑ d ∈ n.divisors,d : ℕ):ℂ) else if n < j then (if j-n ∣ n then ((j-n:ℕ):ℂ) else 0) else (if n-j ∣ n then ((n-j:ℕ):ℂ) else 0)
private lemma flt (n j:ℕ) (h:n<j) : rowF n j = (if j-n∣n then ((j-n:ℕ):ℂ) else 0) := by by_cases hn : n=0 <;> simp [rowF,hn,h,Ne.symm (Nat.ne_of_lt h),show j≠0 by omega]
theorem rowSwap (n j:ℕ) : rowF j n = rowF n j := by
  wlog h : n≤j generalizing n j
  · exact (this j n (by omega)).symm
  rcases Nat.eq_or_lt_of_le h with rfl|hlt
  · rfl
  rw [flt _ _ hlt]
  have hd : j-n ∣ j ↔ j-n ∣ n := by simpa only [Nat.sub_add_cancel h] using (Nat.dvd_add_iff_right (n:=n) (dvd_refl (j-n))).symm
  simp only [rowF,show j≠0 by omega,show n≠j by omega,show ¬j<n by omega,ite_false,hd]
def RF (n:ℕ) : PowerSeries ℂ := mk (rowF n)
def RD (n:ℕ) : PowerSeries ℂ := mk fun i => ((i:ℂ)-(n:ℂ))*rowF n i
def fp (n:ℕ) : PowerSeries ℂ := ∑ d ∈ n.divisors, C (d:ℂ)*(X^(n+d)+X^(n-d)-2*X^n)
def dp (n:ℕ) : PowerSeries ℂ := ∑ d ∈ n.divisors, C ((d:ℂ)^2)*(X^(n+d)-X^(n-d))
theorem except (n i:ℕ) (hn:n≠0) : coeff i (fp n)=rowF n i ∧ coeff i (dp n)=((i:ℂ)-n)*rowF n i := by
  classical
  simp only [fp,dp,map_sum,coeff_C_mul,map_add,map_sub,coeff_X_pow,← map_ofNat (C : ℂ →+* PowerSeries ℂ) 2]
  rcases lt_trichotomy n i with h|rfl|h
  · have hh (d:ℕ) : (i=n+d) ↔ d=i-n := by omega
    have hl (d:ℕ) : i≠n-d := by omega
    simp only [hh,hl,show i≠n by omega,ite_false,mul_zero,sub_zero,add_zero,flt _ _ h]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Nat.mem_divisors]
    by_cases hd : i-n∣n <;> simp [hd,hn,Nat.cast_sub h.le,pow_two]
  · simp only [rowF,hn,ite_false,ite_true,sub_self,zero_mul,Nat.cast_sum,Finset.mul_sum]
    constructor <;> apply Finset.sum_congr rfl <;> intro d hd
    all_goals have hd' := Nat.pos_of_mem_divisors hd
    all_goals simp only [show n ≠ n+d by omega,show n ≠ n-d by omega,ite_false] <;> ring
  · have hnot (d:ℕ) : i≠n+d := by omega
    have hm (d:ℕ) (hd:d∈n.divisors) : (i=n-d) ↔ d=n-i := by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp hd).1; omega
    simp only [hnot,show i≠n by omega,ite_false,zero_add,mul_zero,sub_zero,zero_sub,mul_neg,Finset.sum_neg_distrib]
    have he (f:ℕ → ℂ) : (∑ d ∈ n.divisors, f d*(if i=n-d then 1 else 0)) = (if n-i∣n then f (n-i) else 0) := by
      calc _ = ∑ d ∈ n.divisors, (if d=n-i then f d else 0) := Finset.sum_congr rfl (fun d hd => by simp only [hm d hd]; split_ifs <;> simp)
           _ = _ := by rw [Finset.sum_ite_eq']; by_cases h : n-i∣n <;> simp [Nat.mem_divisors,hn,h]
    rw [he,he]; simp only [rowF,hn,h.ne,not_lt_of_ge h.le,ite_false]; by_cases hd : n-i∣n <;> simp [hd,Nat.cast_sub h.le] <;> ring
end
end V7.Lambert
