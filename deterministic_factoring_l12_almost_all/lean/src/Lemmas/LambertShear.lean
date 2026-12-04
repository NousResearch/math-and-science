import Lemmas.LambertDiscOfOverlap
open PowerSeries
namespace V7.Lambert
noncomputable section
abbrev H := HahnSeries ℤ ℂ
def hT (k:ℤ) : H := HahnSeries.single k 1
private def uH : Hˣ := ⟨hT 1,hT (-1),by simp [hT,HahnSeries.single_mul_single],by simp [hT,HahnSeries.single_mul_single]⟩
def atH : L →+* H := LaurentPolynomial.eval₂ HahnSeries.C uH
private lemma sz (k:ℤ) : ((uH^k : Hˣ) : H) = hT k := by
  cases k with
  | ofNat n => change ((uH^n : Hˣ) : H)=_; rw [Units.val_pow_eq_pow_val]; change (HahnSeries.single (1:ℤ) (1:ℂ))^n=_; simp [hT,HahnSeries.single_pow]
  | negSucc n => rw [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]; change (HahnSeries.single (-1:ℤ) (1:ℂ))^(n+1)=_; simp [hT,HahnSeries.single_pow]; rw [show -1+ -(n:ℤ) = Int.negSucc n by omega]
theorem atH_T (i:ℤ) : atH (LaurentPolynomial.T i)=hT i := (LaurentPolynomial.eval₂_T _ _ _).trans (sz i)
theorem atH_C (a:ℂ) : atH (LaurentPolynomial.C a)=HahnSeries.C a := LaurentPolynomial.eval₂_C _ _ _
theorem atH_coeff (P:L) (i:ℤ) : (atH P).coeff i=P.coeff i := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add,HahnSeries.coeff_add,hp,hq]
  | C_mul_T n a => rw [atH,LaurentPolynomial.eval₂_C_mul_T,sz,HahnSeries.C_apply]; simp only [hT,HahnSeries.single_mul_single,zero_add,mul_one,HahnSeries.coeff_single,← LaurentPolynomial.single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]; by_cases e : i=n <;> simp [e,eq_comm]
def shear : PowerSeries L →+* PowerSeries H := (rescale (hT 1)).comp (map atH)
theorem shearCoeff (p:PowerSeries L) (n:ℕ) (i:ℤ) : (coeff n (shear p)).coeff i=(coeff n p).coeff (i-n) := by
  simp only [shear,RingHom.comp_apply,coeff_rescale,coeff_map,hT,HahnSeries.single_pow,nsmul_eq_mul,mul_one,one_pow,HahnSeries.coeff_single_mul,one_mul,atH_coeff]
abbrev incl := HahnSeries.ofPowerSeries ℤ ℂ
theorem zeroOfSymmetricChart (G : PowerSeries (PowerSeries ℂ)) (hg : transposePS ℂ G=G) (he : shear (mk laurQuot)=map incl G) : disc (1/12:ℂ)=0 := by
  have h (j:ℕ) (i:ℤ) := congrArg (fun p:PowerSeries H => (coeff j p).coeff i) he
  simp only [shearCoeff,coeff_mk,coeff_map,incl,PowerSeries.coeff_coe] at h
  apply discZeroOfOverlap
  · intro i j
    have a := h j (i:ℤ); have b := h i (j:ℤ)
    simp only [Int.natCast_nonneg,not_lt.mpr,ite_false,Int.natAbs_natCast] at a b
    rw [a,b,← hg,coefTr,hg]
  · intro n k hk
    have a := h n ((n:ℤ)-k)
    simpa [show (n:ℤ)-k<0 by omega] using a
end
end V7.Lambert
