import Lemmas.IndexCoordinateRelations
open Polynomial UpperHalfPlane
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
lemma idxMatch {p:ℕ} [Fact p.Prime] (hp:3<p) {K:Type} [Field K] (i:ZMod p→+*K) (a b J G W:K) (hx:-48*a≠0) (hJ:J*((-48*a)^3-(864*b)^2)=1728*(-48*a)^3) (hG:G*((-48*a)^3-(864*b)^2)*1990656=1728*(-48*a)^2*(864*b)) (hW:W*((-48*a)^3-(864*b)^2)=1728*1990656*(-48*a)*(864*b)) : disc a b ≠ 0 ∧ J=jInv a b ∧ G=g a b ∧ W=w a b := by
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 3).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have e2 : (2:K)≠0 := by simpa only [map_ofNat,map_zero] using i.injective.ne h2
  have e3 : (3:K)≠0 := by simpa only [map_ofNat,map_zero] using i.injective.ne h3
  have hc : (1728:K)≠0 := by convert mul_ne_zero (pow_ne_zero 6 e2) (pow_ne_zero 3 e3) using 1;norm_num
  have hc' : (1990656:K)≠0 := by convert mul_ne_zero (pow_ne_zero 13 e2) (pow_ne_zero 5 e3) using 1;norm_num
  have hd0 : (-48*a)^3-(864*b)^2=1728*disc a b := by unfold disc;ring
  rw [hd0] at hJ hG hW
  have hd : disc a b≠0 := by intro h;rw [h,mul_zero,mul_zero] at hJ;exact mul_ne_zero hc (pow_ne_zero _ hx) hJ.symm
  refine ⟨hd, ?_, ?_, ?_⟩
  · apply (eq_div_iff hd).mpr;apply mul_left_cancel₀ hc;linear_combination hJ
  · apply (eq_div_iff hd).mpr;apply mul_left_cancel₀ (mul_ne_zero hc hc');linear_combination hG
  · apply (eq_div_iff hd).mpr;apply mul_left_cancel₀ hc;linear_combination hW
lemma idxDSeries {p:ℕ} [Fact p.Prime] (hp:3<p) {k:Type} [Field k] (i:ZMod p→+*k) (f:R6→+*ZMod p) (j gs ws:ℕ→R6) (hq:∀ z:ℍ, HasSum (fun n=>rc (j n)*(Q z)^n) (Q z*jp z) ∧ HasSum (fun n=>rc (gs n)*(Q z)^n) (Q z*g (aa z) (bb z)) ∧ HasSum (fun n=>rc (ws n)*(Q z)^n) (Q z*w (aa z) (bb z))) : (idxScalarPolynomial p).eval₂ (idxK.comp i) (idxSpec i f j) = (idxSpec i f ws)^p * idxSpec i f gs := by
  obtain ⟨hx,hJ,hG,hW⟩:=idxCoordinateRelations i f j gs ws hq
  obtain ⟨h4,h6⟩:=idxESpecial hp f
  let a := idxImg i (seriesA p);let b:=idxImg i (seriesB p)
  have hc (z:ZMod p) : idxImg i (PowerSeries.C z) = idxK (i z) := by change (algebraMap _ _) (PowerSeries.map i (PowerSeries.C z)) = _;rw [PowerSeries.map_C];rfl
  have H4 : idxImg i (PowerSeries.map f (PowerSeries.mk idxE4)) = -48*a := by rw [h4,map_mul,hc,map_neg,map_ofNat,map_neg,map_ofNat]
  have H6 : idxImg i (PowerSeries.map f (PowerSeries.mk idxE6)) = 864*b := by rw [h6,map_mul,hc,map_ofNat,map_ofNat]
  dsimp only at hx hJ hG hW
  rw [H4] at hx;rw [H4,H6] at hJ hG hW
  obtain ⟨hd,hj,hg,hw⟩ := idxMatch hp (idxK.comp i) a b _ _ _ hx hJ hG hW
  rw [hj,hg,hw,idxScalarPolynomialEval p hp _ _ _ hd, idxHasseScalar p hp (idxImg i),one_pow,mul_one]
/-- The full two-variable congruence with an explicit coefficient polynomial. -/
theorem indexCIdentity (p:ℕ) [Fact p.Prime] (hp:3<p) (P:Polynomial (Polynomial R6)) (hP:CProduct p P) (f:R6→+*ZMod p) : P.map (Polynomial.mapRingHom f) = X^(p+1) - C (idxScalarPolynomial p)*X := by
  obtain ⟨f',k,hk,i,j,gs,ws,hq,hr⟩ := indexCSeries p hp P hP
  letI : Field k := hk
  obtain rfl := idxUniqueReduction f' f
  let H := idxSpec i f'
  let e := eval₂RingHom (idxK.comp i) (H j)
  have hcomp : e.comp (Polynomial.mapRingHom f') = eval₂RingHom ((idxK.comp i).comp f') (H j) := by apply RingHom.ext;intro b;exact b.eval₂_map f' _ _
  apply Polynomial.map_injective e (idxSubstInj i f' j (fun z=>(hq z).1))
  rw [Polynomial.map_map,hcomp,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_mul,map_C,map_X]
  have hd := idxDSeries hp i f' j gs ws hq
  change _ = X^(p+1)-C ((idxScalarPolynomial p).eval₂ (idxK.comp i) (H j))*X
  rw [hd];exact hr
end
end V7
