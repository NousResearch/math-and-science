import Lemmas.IndexEvalFaithful
import Lemmas.IndexCoeffPlace
import Lemmas.IndexFrobenius
import Lemmas.IndexPoleInjective
open Polynomial UpperHalfPlane
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
abbrev idxZeta (p:ℕ) := Complex.exp (2*Real.pi*Complex.I/(p:ℂ))
lemma idxRotQ (p:ℕ) (hp:0<p) (i:Fin p) (z:ℍ) : Q (cuspBranchH hp i.castSucc (cuspBranchH hp (Fin.last p) z)) = idxZeta p ^ i.val * Q z := by
  have hp' : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam,cuspBHCast,cuspBHLast,Complex.ofReal_one,div_one,idxZeta,← Complex.exp_nat_mul,←Complex.exp_add];congr 1;field_simp;ring
lemma idxMapSeries {p:ℕ} {B:Subring ℂ} {k:Type} [Field k] (e:B→+*k) (u:R6→+*B) (i:ZMod p→+*k) (f:R6→+*ZMod p) (h:e.comp u=i.comp f) (A:PowerSeries R6) : PowerSeries.map e (PowerSeries.map u A) = PowerSeries.map i (PowerSeries.map f A) := by ext n;simp only [PowerSeries.coeff_map];exact DFunLike.congr_fun h _
lemma idxRescaleMap {B:Subring ℂ} {k:Type} [Field k] (e:B→+*k) (s:B) (hs:e s=1) (n:ℕ) (A:PowerSeries B) : PowerSeries.map e (PowerSeries.rescale (s^n) A) = PowerSeries.map e A := by ext j;simp [PowerSeries.coeff_rescale,hs]
lemma idxExpandRed {B:Subring ℂ} {k:Type} [Field k] {p:ℕ} [Fact p.Prime] (e:B→+*k) (u:R6→+*B) (i:ZMod p→+*k) (f:R6→+*ZMod p) (h:e.comp u=i.comp f) (A:PowerSeries R6) : PowerSeries.map e (PowerSeries.expand p (Fact.out:p.Prime).ne_zero (PowerSeries.map u A)) = (PowerSeries.map e (PowerSeries.map u A))^p := by rw [PowerSeries.map_expand,idxMapSeries e u i f h A,←PowerSeries.map_expand,idxPSFrob,map_pow]
lemma idxQExpansion {B:Subring ℂ} {A : PowerSeries B} {v:ℍ→ℂ} (hA:idxEval B A v) (p:ℕ) (hp:0<p) : idxEval B (PowerSeries.expand p hp.ne' A) (fun z => v (cuspBranchH hp (Fin.last p) z)) := by
  intro z;rw [PowerSeries.map_expand];apply cuspExpandHasSum;simpa only [← indexQlast p hp] using hA (cuspBranchH hp (Fin.last p) z)
lemma idxQRotation {B:Subring ℂ} {A : PowerSeries B} {v:ℍ→ℂ} (hA:idxEval B A v) (p:ℕ) (hp:0<p) (s:B) (hs:(s:ℂ)=idxZeta p) (i:Fin p) : idxEval B (PowerSeries.rescale (s^i.val) A) (fun z => v (cuspBranchH hp i.castSucc (cuspBranchH hp (Fin.last p) z))) := by
  intro z;apply (hA _).congr_fun;intro n;rw [idxRotQ, ←hs];simp only [PowerSeries.coeff_map,PowerSeries.coeff_rescale,map_mul,map_pow,mul_pow,Subring.subtype_apply];ring
lemma idxLiftVal {B: Subring ℂ} {K:Type*} [Field K] (e : idxPairs B →+* K) (h:IsUnit (e (idxX B))) (a : idxPairs B) (n:ℕ) : idxLift e h ((algebraMap _ (idxLoc B) a)*(IsLocalization.Away.invSelf (idxX B))^n) = e a/(e (idxX B))^n := by
  let x := idxX B
  have hinv := congrArg (idxLift e h) (IsLocalization.Away.mul_invSelf (S:=idxLoc B) x)
  change idxLift e h ((algebraMap _ _) x * _) = _ at hinv
  simp only [map_mul,map_one,idxLift,IsLocalization.Away.lift_eq] at hinv
  rw [map_mul,map_pow,idxLift,IsLocalization.Away.lift_eq]
  have hI : (IsLocalization.Away.lift (S:=idxLoc B) x h) (IsLocalization.Away.invSelf x) = (e x)⁻¹ := by apply eq_inv_of_mul_eq_one_left;simpa [mul_comm] using hinv
  rw [hI,div_eq_mul_inv,inv_pow]
def idxAn (B:Subring ℂ) : idxLoc B →+* (ℍ → ℂ) := idxLift (idxFun B) (Pi.isUnit_iff.mpr (fun _ => isUnit_iff_ne_zero.mpr (Function.Periodic.qParam_ne_zero _)))
lemma idxAn_inj (B:Subring ℂ) : Function.Injective (idxAn B) := idxLiftInj _ _ (idxFun_inj B)
def idxRedBase {B: Subring ℂ} {k:Type} [Field k] (e:B→+*k) : idxPairs B →+* idxFrac k := (algebraMap _ _).comp ((PowerSeries.map e).comp (idxSeries B))
def idxRed {B: Subring ℂ} {k:Type} [Field k] (e:B→+*k) : idxLoc B →+* idxFrac k := idxLift (idxRedBase e) (by change IsUnit (algebraMap (PowerSeries k) (idxFrac k) (PowerSeries.map e PowerSeries.X));rw [PowerSeries.map_X,isUnit_iff_ne_zero];exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero)
def idxC {B: Subring ℂ} (u:R6→+*B) : R6 →+* idxLoc B := (algebraMap _ _).comp ((idxConst B).comp u)
lemma idxAnC {B:Subring ℂ} (u:R6→+*B) (a:R6) (z:ℍ) : idxAn B (idxC u a) z = (u a:ℂ) := by simp only [idxAn,idxLift,idxC,RingHom.comp_apply,IsLocalization.Away.lift_eq];rfl
lemma idxRedC {B:Subring ℂ} {k:Type} [Field k] (u:R6→+*B) (e:B→+*k) (a:R6) : idxRed e (idxC u a) = algebraMap (PowerSeries k) (idxFrac k) (PowerSeries.C (e (u a))) := by rw [idxRed,idxC,RingHom.comp_apply,idxLift,IsLocalization.Away.lift_eq];change (algebraMap _ _) (PowerSeries.map e (PowerSeries.C _)) = _;rw [PowerSeries.map_C]
def idxClear {B:Subring ℂ} (a : idxPairs B) (n:ℕ) : idxLoc B := (algebraMap _ _ a)*(IsLocalization.Away.invSelf (idxX B))^n
lemma idxAnClear {B:Subring ℂ} (a : idxPairs B) (n:ℕ) (z:ℍ) : idxAn B (idxClear a n) z = (idxFun B a z)/(Q z)^n := by
  let v := (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp (idxFun B)
  have h : IsUnit (v (idxX B)) := isUnit_iff_ne_zero.mpr (Function.Periodic.qParam_ne_zero _)
  have he : (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp (idxAn B) = idxLift v h := by
    apply IsLocalization.ringHom_ext (.powers (idxX B)); ext a
    change idxAn B ((algebraMap _ _) a) z = idxLift v h ((algebraMap _ _) a)
    rw [idxLift,idxAn,idxLift,IsLocalization.Away.lift_eq,IsLocalization.Away.lift_eq];rfl
  exact (DFunLike.congr_fun he _).trans (idxLiftVal v h a n)
lemma idxRedClear {B:Subring ℂ} {k:Type} [Field k] (e:B→+*k) (a : idxPairs B) (n:ℕ) : idxRed e (idxClear a n) = (algebraMap (PowerSeries k) (idxFrac k)) (PowerSeries.map e (idxSeries B a)) / ((algebraMap _ _) (PowerSeries.X (R:=k)))^n := by
  have H := idxLiftVal (idxRedBase e) (show IsUnit (idxRedBase e (idxX B)) by change IsUnit (algebraMap (PowerSeries k) (idxFrac k) (PowerSeries.map e PowerSeries.X));rw [PowerSeries.map_X,isUnit_iff_ne_zero];exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero) a n
  refine H.trans ?_
  change _ / ((algebraMap _ _) (PowerSeries.map e PowerSeries.X))^n = _;rw [PowerSeries.map_X];rfl
end
end V7
