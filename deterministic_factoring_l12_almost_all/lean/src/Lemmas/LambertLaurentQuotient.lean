import Lemmas.LambertLaurentNumerator
open PowerSeries
namespace V7.Lambert
noncomputable section
private abbrev t (k:ℤ) : L := LaurentPolynomial.T k
private abbrev z : L := t 1-1
private abbrev I : L →+* L := LaurentPolynomial.invert.toRingHom
private theorem iT (k:ℤ) : I (t k)=t (-k) := LaurentPolynomial.invert_T _
private theorem iC (a:ℂ) : I (LaurentPolynomial.C a)=LaurentPolynomial.C a := LaurentPolynomial.invert_C _
private theorem vinv : t (-1)*t 1=1 := by rw [← LaurentPolynomial.T_add]; norm_num [t,LaurentPolynomial.T_zero]
private theorem iZ : I z = -t (-1)*z := by rw [map_sub,map_one,iT]; dsimp only [z]; linear_combination vinv
private theorem iS (n:ℕ) : I (ltS n) = t (-1)^2 * ltS n := by
  have h (d:ℕ) : I (t (d:ℤ) + t (-(d:ℤ)) - 2) = t (d:ℤ) + t (-(d:ℤ)) - 2 := by rw [map_sub,map_add,map_ofNat,iT,iT,neg_neg,add_comm]
  change I (if n=0 then t 1+LaurentPolynomial.C (1/12:ℂ)*z^2 else z^2*∑ d ∈ n.divisors, LaurentPolynomial.C (d:ℂ)*(t (d:ℤ)+t (-(d:ℤ))-2)) = _
  by_cases hn : n=0
  · simp only [hn,ite_true,ltS,map_add,map_mul,map_pow,iT,iZ,iC]; change _ = t (-1)^2 * (t 1+LaurentPolynomial.C (1/12:ℂ)*z^2); linear_combination -t (-1)*vinv
  · rw [if_neg hn,map_mul,map_pow,iZ,map_sum]; simp only [map_mul,h,iC]; change _ = t (-1)^2*(if n=0 then _ else _); rw [if_neg hn]; ring
private theorem iD (n:ℕ) : I (ltD n) = t (-1)^3 * ltD n := by
  have h (d:ℕ) : I (t (d:ℤ) - t (-(d:ℤ))) = -(t (d:ℤ) - t (-(d:ℤ))) := by rw [map_sub,iT,iT,neg_neg]; ring
  change I (if n=0 then -t 1*(t 1+1) else z^3*∑ d ∈ n.divisors, LaurentPolynomial.C ((d:ℂ)^2)*(t (d:ℤ)-t (-(d:ℤ)))) = _
  by_cases hn : n=0
  · simp only [hn,ite_true,ltD,map_neg,map_mul,map_add,map_one,iT]; change _ = t (-1)^3*(-t 1*(t 1+1)); linear_combination (t (-1)+t (-1)^2+t (-1)^2*t 1)*vinv
  · rw [if_neg hn,map_mul,map_pow,iZ,map_sum]; simp only [map_mul,h,iC,mul_neg,Finset.sum_neg_distrib]; change _ = t (-1)^3*(if n=0 then _ else _); rw [if_neg hn]; ring
private theorem iA (a:PowerSeries ℂ) : map I (map LaurentPolynomial.C a)=map LaurentPolynomial.C a := by apply PowerSeries.ext; intro n; simp only [coeff_map,iC]
theorem laurNum_invert : map I laurNum=C (t (-1))^6*laurNum := by
  have hS : map I (mk ltS) = C (t (-1))^2*(mk ltS) := by apply PowerSeries.ext; intro n; rw [coeff_map,coeff_mk,iS,← map_pow,coeff_C_mul,coeff_mk]
  have hD : map I (mk ltD) = C (t (-1))^3*(mk ltD) := by apply PowerSeries.ext; intro n; rw [coeff_map,coeff_mk,iD,← map_pow,coeff_C_mul,coeff_mk]
  have hZ : map I (C z) = -(C (t (-1)))*C z := by rw [map_C,iZ,map_mul,map_neg]
  unfold laurNum
  generalize hs : mk ltS = S at hS ⊢
  generalize hd : mk ltD = D at hD ⊢
  change map I (D^2-4*(S^3+map LaurentPolynomial.C (aa (1/12))*C z^4*S+map LaurentPolynomial.C (bb (1/12))*C z^6)) = _
  generalize hz : C z = Z at hZ ⊢
  simp only [map_sub,map_pow,map_mul,map_add,map_ofNat,hS,hD,iA,hZ]; ring
def laurQuot (n:ℕ) : L := z * (laurNum_pole_free n).choose
theorem laurQuot_spec (n:ℕ) : coeff n laurNum=z^6*laurQuot n := by rw [laurQuot, ← mul_assoc, ← pow_succ]; exact (laurNum_pole_free n).choose_spec
private lemma aug (P:L) : P.coeff.sum (fun _ x => x) = LaurentPolynomial.eval₂ (RingHom.id _) 1 P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,← hp,← hq]; exact Finsupp.sum_add_index' (by simp) (by simp)
  | C_mul_T n a => rw [LaurentPolynomial.eval₂_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]; simp
 theorem laurQuot_normal (n:ℕ) : (laurQuot n).coeff.sum (fun _ x => x)=0 := by rw [aug,laurQuot,map_mul,map_sub,map_one,LaurentPolynomial.eval₂_T]; simp
 theorem laurQuot_invert (n:ℕ) (k:ℤ) : (laurQuot n).coeff (-k)=(laurQuot n).coeff k := by
  have H := congrArg (coeff n) laurNum_invert
  rw [coeff_map, ← map_pow,coeff_C_mul,laurQuot_spec,map_mul,map_pow,iZ] at H
  have hv : t (-1) ≠ 0 := by intro h; have h' := vinv; rw [h,zero_mul] at h'; exact zero_ne_one h'
  have hz : z ≠ 0 := by
    intro h
    have h' := congrArg (atUnit ℂ) h
    simp [z,t,atUnit,LaurentPolynomial.eval₂_T,torusUnit] at h'
  have H' : (t (-1)^6*z^6)*I (laurQuot n) = (t (-1)^6*z^6)*laurQuot n := by linear_combination H
  have hh := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hz)) H'
  exact (LaurentPolynomial.invert_apply _ _).symm.trans (congrArg (fun p:L => p.coeff k) hh)
end
end V7.Lambert
