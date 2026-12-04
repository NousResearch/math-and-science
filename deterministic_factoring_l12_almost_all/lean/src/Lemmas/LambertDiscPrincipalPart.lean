import Lemmas.LambertSliceJet
open PowerSeries
namespace V7.Lambert
private theorem tExp : ∃ r : PowerSeries (PowerSeries ℂ), tt (1/12 : ℂ) = 1+X+C (C (1/12:ℂ))*X^2+C (sigQ 3)*X^4-C (sigQ 3)*X^5 + C ((sigQ 5+11*sigQ 3)*C (1/12:ℂ))*X^6 + X^7*r := by
  choose k hk using sliceExp
  refine ⟨mk (fun m => mk (fun n => coeff m (k n))), ?_⟩
  apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  simp only [tt,coeff_mk]
  rw [hk n]
  have el (j : ℕ) (S : PowerSeries ℂ) : coeff j (11*S) = 11 * coeff j S := by rw [← map_ofNat (C : ℂ →+* PowerSeries ℂ) 11, coeff_C_mul]
  by_cases hn : n=0 <;> by_cases hm : m<7
  all_goals first
    | have h7 : 7 ≤ m := by omega
      simp only [hn, ite_false, ite_true, map_add,map_sub,coeff_one,coeff_X,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul', coeff_mk, show m≠0 by omega,show m≠1 by omega,show m≠2 by omega,show m≠4 by omega,show m≠5 by omega,show m≠6 by omega, h7, mul_zero, add_zero,zero_add, sub_zero]
    | interval_cases m <;> norm_num only [hn, ite_false,ite_true,map_add,map_sub,coeff_one,coeff_X,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul', coeff_mk, coeff_mul_C, coeff_C, map_zero, mul_zero, zero_mul, mul_one,one_mul,add_zero,zero_add,sub_zero,sigQ,el] <;> ring
private theorem cutJet {R : Type*} [CommRing R] (a b u : R) (hu : 12*u=1) (r : PowerSeries R) : let S : PowerSeries R := 1+X+C u*X^2+C a*X^4-C a*X^5 + C ((b+11*a)*u)*X^6 + X^7*r; X^7 ∣ ((1+X)*(X*derivative S-2*S))^2 -4*(S^3 + C (-3*u^2-5*a)*X^4*S+C (2*u^3-7*b*u)*X^6) := by
  let I : Ideal (PowerSeries R) := Ideal.span {X^7}
  let f := Ideal.Quotient.mk I
  have hx : f X^7 = 0 := by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hU : 12*f (C u)=1 := by simpa only [RingHom.comp_apply,map_mul,map_one,map_ofNat] using congrArg (f.comp C) hu
  dsimp only
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change f _ = 0
  simp only [map_add,map_sub,Derivation.leibniz,derivative_pow,derivative_X,derivative_C,Derivation.map_one_eq_zero,smul_eq_mul,Nat.reduceSub,Nat.cast_ofNat]
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,mul_zero,add_zero,zero_add,mul_one]
  generalize f X = x at hx ⊢
  generalize f (C u) = i at hU ⊢
  generalize f (C a) = A
  generalize f (C b) = B
  rw [hx]; simp only [zero_mul,add_zero]
  have hn (n : ℕ) (h : 7 ≤ n) : x^n = 0 := by rw [← Nat.sub_add_cancel h,pow_add,hx,mul_zero]
  ring_nf
  simp (disch := decide) only [hn,zero_mul,add_zero,sub_zero]
  linear_combination -(x^2 + 2*x^3 + x^4 + 26*A*x^6)*hU
private theorem coeffs : aa (1/12:ℂ) = -3*(C (1/12:ℂ))^2 -5*sigQ 3 ∧ bb (1/12:ℂ) = 2*(C (1/12:ℂ))^3 -7*sigQ 5*C (1/12:ℂ) := by
  constructor <;> apply PowerSeries.ext <;> intro n <;> by_cases h : n=0 <;> simp only [aa,bb,coeff_mk,h,ite_false,ite_true,sigQ,← map_pow, ← map_ofNat (C : ℂ →+* PowerSeries ℂ) 2, ← map_ofNat (C : ℂ →+* PowerSeries ℂ) 3, ← map_ofNat (C : ℂ →+* PowerSeries ℂ) 5, ← map_ofNat (C : ℂ →+* PowerSeries ℂ) 7, ← map_neg, ← map_mul, map_sub,coeff_C_mul,coeff_mul_C,coeff_C,sigS] <;> simp [h] <;> ring

theorem discPrincipalPart : X^7 ∣ disc (1/12 : ℂ) := by
  obtain ⟨r, hr⟩ := tExp
  unfold disc
  rw [hr,coeffs.1,coeffs.2]
  apply cutJet
  simpa only [map_mul,map_one,map_ofNat] using congrArg (C : ℂ →+* PowerSeries ℂ) (show 12*(1/12:ℂ)=1 by norm_num)
end V7.Lambert
