import Lemmas.CuspTruncatedNorm
open Polynomial
namespace V7
noncomputable section
private def rotRemainder (p:ℕ) (Q:ℂ) (c:ℕ → ℂ) : Polynomial ℂ := ∑ r : Fin p, C (∑' m:ℕ, c (m*p+r.val)*Q^m) * X^r.val
private lemma eval_rotRemainder (p:ℕ) [NeZero p] (x:ℂ) (c:ℕ→ℂ) (a:ℂ) (hs : HasSum (fun n => c n * x^n) a) : (rotRemainder p (x^p) c).eval x = a := by
  let e : (Fin p × ℕ) ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv p).symm
  let F : Fin p × ℕ → ℂ := fun kl => c (kl.2*p+kl.1.val) * x^(kl.2*p+kl.1.val)
  have he : HasSum F a := by
    change HasSum ((fun n => c n*x^n) ∘ ⇑e) a
    exact (e.hasSum_iff (f:=fun n => c n*x^n)).mpr hs
  have hsum : ∑ r : Fin p, ∑' m : ℕ, F (r,m) = a := by
    have h := he.summable.tsum_prod
    rw [tsum_fintype (fun r : Fin p => ∑' m:ℕ,F (r,m))] at h
    exact h.symm.trans he.tsum_eq
  rw [←hsum]; simp only [rotRemainder,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow]
  apply Finset.sum_congr rfl; intro r _
  rw [←tsum_mul_right]
  congr 1; funext m
  dsimp [F]; rw [pow_add, Nat.mul_comm m p, pow_mul]; ring
/-- The rotated analytic norm is a single resultant in the residue-class subseries. -/
theorem cuspAnalyticNorm (p:ℕ) (hp:0<p) (ζ t : ℂ) (hζ:IsPrimitiveRoot ζ p) (ht:t≠0) (c : ℕ → ℂ) (a : Fin p → ℂ) (hs : ∀ i:Fin p, HasSum (fun n => c n * (ζ^i.val*t)^n) (a i)) : (X^p-C (t^p)).resultant (∑ r:Fin p, C (∑' m:ℕ, c (m*p+r.val)*(t^p)^m) * X^r.val) p p = ∏ i : Fin p,a i := by
  have : NeZero p := ⟨hp.ne'⟩
  let P := rotRemainder p (t^p) c
  have e (i : Fin p) : P.eval (ζ^i.val*t) = a i := by
    have hpow : (ζ^i.val*t)^p=t^p := by rw [mul_pow,←pow_mul,Nat.mul_comm i.val p,pow_mul,hζ.pow_eq_one];simp
    change (rotRemainder p (t^p) c).eval (ζ^i.val*t) = _
    rw [←hpow]; exact eval_rotRemainder p _ c _ (hs i)
  have hdeg : P.natDegree ≤ p := by
    apply natDegree_sum_le_of_forall_le; intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact i.isLt.le)
  have hfact : (X^p-C (t^p) : Polynomial ℂ) = ∏ i : Fin p, (X-C (ζ^i.val*t)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)) (monic_X_pow_sub_C _ hp.ne')
    · apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij; apply isCoprime_X_sub_C_of_isUnit_sub; apply isUnit_iff_ne_zero.mpr; apply sub_ne_zero.mpr; intro he
        exact hij (Fin.ext (hζ.pow_inj i.isLt j.isLt (mul_right_cancel₀ ht he)))
      · intro i _; apply dvd_iff_isRoot.mpr
        simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,mul_pow,←pow_mul]
        rw [Nat.mul_comm i.val p,pow_mul,hζ.pow_eq_one]; simp
    · rw [natDegree_X_pow_sub_C,natDegree_finsetProd_X_sub_C_eq_card]; simp
  let L : Fin p → Polynomial ℂ := fun i => X-C (ζ^i.val*t)
  have hL : (∏ i : Fin p,L i).natDegree = p := by dsimp [L]; rw [natDegree_finsetProd_X_sub_C_eq_card];simp
  have hlead : ∏ i : Fin p, (L i).leadingCoeff ≠ 0 := by simp only [L,leadingCoeff_X_sub_C, Finset.prod_const_one]; exact one_ne_zero
  have hres := resultant_prod_left Finset.univ L _ p hlead hdeg
  rw [hL] at hres
  change (X^p-C (t^p)).resultant P p p = _
  rw [hfact]; simpa only [L,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hdeg,e] using hres
end
end V7
