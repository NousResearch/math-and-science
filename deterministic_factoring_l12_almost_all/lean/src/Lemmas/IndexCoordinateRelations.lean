import Lemmas.IndexEisensteinSeries
import Lemmas.IndexHasseTerms
open Polynomial UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
def idxImg {p:ℕ} {k:Type} [Field k] (i:ZMod p→+*k) : PowerSeries (ZMod p) →+* idxFrac k := (algebraMap _ _).comp (PowerSeries.map i)
def idxSpec {p:ℕ} {k:Type} [Field k] (i:ZMod p→+*k) (f:R6→+*ZMod p) (a:ℕ→R6) := idxLaur (PowerSeries.map i (PowerSeries.map f (PowerSeries.mk a)))
lemma idxCoordinateRelations {p:ℕ} {k:Type} [Field k] (i:ZMod p→+*k) (f:R6→+*ZMod p) (j gs ws:ℕ→R6) (hq:∀ z:ℍ, HasSum (fun n=>rc (j n)*(Q z)^n) (Q z*jp z) ∧ HasSum (fun n=>rc (gs n)*(Q z)^n) (Q z*g (aa z) (bb z)) ∧ HasSum (fun n=>rc (ws n)*(Q z)^n) (Q z*w (aa z) (bb z))) : let E := fun a:ℕ→R6 => idxImg i (PowerSeries.map f (PowerSeries.mk a)); let x:=E idxE4;let y:=E idxE6;let d:=x^3-y^2;let H:=idxSpec i f; x≠0 ∧ H j*d=1728*x^3 ∧ H gs*d*1990656=1728*x^2*y ∧ H ws*d=1728*1990656*x*y := by
  let B:=rc.range
  let u := rc.rangeRestrict
  have hu : B.subtype.comp u=rc := rfl
  let equiv := RingEquiv.ofBijective u ⟨fun _ _ h=>indexRcInj (congrArg Subtype.val h),RingHom.rangeRestrict_surjective rc⟩
  let e := (i.comp f).comp equiv.symm.toRingHom
  have hef : e.comp u = i.comp f := by apply RingHom.ext;intro a;exact congrArg (i.comp f) (equiv.symm_apply_apply a)
  let pair (a:ℕ→R6) (v:ℍ→ℂ) (hs:∀ z,HasSum (fun n=>rc (a n)*(Q z)^n) (v z)) : idxPairs B := ⟨(PowerSeries.map u (PowerSeries.mk a),v),by intro z;apply (hs z).congr_fun;intro n;simp only [PowerSeries.coeff_map,PowerSeries.coeff_mk];rfl⟩
  let jp' := fun z:ℍ=>jp z
  let gp := fun z:ℍ=>g (aa z) (bb z)
  let wp := fun z:ℍ=>w (aa z) (bb z)
  let M := idxClear (pair j (fun z=>Q z*jp' z) (fun z=>(hq z).1)) 1
  let G := idxClear (pair gs (fun z=>Q z*gp z) (fun z=>(hq z).2.1)) 1
  let W := idxClear (pair ws (fun z=>Q z*wp z) (fun z=>(hq z).2.2)) 1
  let E4 := idxClear (pair idxE4 E₄ (fun z=>(idxESums z).1)) 0
  let E6 := idxClear (pair idxE6 E₆ (fun z=>(idxESums z).2)) 0
  let D := E4^3-E6^2
  have an (a v hs n) (z:ℍ) : idxAt B z (idxClear (pair a v hs) n) = v z/(Q z)^n := idxAnClear ..
  have red (a v hs n) : idxRed e (idxClear (pair a v hs) n) = idxImg i (PowerSeries.map f (PowerSeries.mk a)) / ((algebraMap _ _) (PowerSeries.X (R:=k)))^n := by rw [idxRedClear];change (algebraMap _ _) (PowerSeries.map e (PowerSeries.map u _))/_=_;rw [idxMapSeries e u i f hef];rfl
  have A (z:ℍ) : idxAt B z D = (E₄ z)^3-(E₆ z)^2 := by simp only [D,map_sub,map_pow,E4,E6,an,pow_zero,div_one]
  have cp (z:ℍ) : (E₄ z)^3-(E₆ z)^2=1728*disc (aa z) (bb z) := by rw [disc_eq_modularDiscriminant,discriminant_eq_E₄_cube_sub_E₆_sq];ring
  have m : M*D=1728*E4^3 := by
    apply idxAn_inj;funext z;change (idxAt B z) _ = (idxAt B z) _;simp only [map_mul,map_pow,map_ofNat,M,E4,an,A,pow_one,pow_zero,div_one];rw [show Q z*jp' z/Q z=jp z by field_simp [Function.Periodic.qParam_ne_zero];rfl,cp,jp,jInv];field_simp [show disc (aa z) (bb z)≠0 by rw [disc_eq_modularDiscriminant];exact discriminant_ne_zero z];rw [aa_eq_neg_E₄_div];ring
  have g0 : G*D*1990656=1728*E4^2*E6 := by
    apply idxAn_inj;funext z;change (idxAt B z) _ = (idxAt B z) _;simp only [map_mul,map_ofNat,map_pow,G,E4,E6,an,A,pow_one,pow_zero,div_one];rw [show Q z*gp z/Q z=gp z by field_simp [Function.Periodic.qParam_ne_zero],cp];unfold gp g;field_simp [show disc (aa z) (bb z)≠0 by rw [disc_eq_modularDiscriminant];exact discriminant_ne_zero z];rw [aa_eq_neg_E₄_div,bb_eq_E₆_div];ring
  have w0 : W*D=1728*1990656*E4*E6 := by
    apply idxAn_inj;funext z;change (idxAt B z) _ = (idxAt B z) _;simp only [map_mul,map_ofNat,W,E4,E6,an,A,pow_one,pow_zero,div_one];rw [show Q z*wp z/Q z=wp z by field_simp [Function.Periodic.qParam_ne_zero],cp];unfold wp w;field_simp [show disc (aa z) (bb z)≠0 by rw [disc_eq_modularDiscriminant];exact discriminant_ne_zero z];rw [aa_eq_neg_E₄_div,bb_eq_E₆_div];ring
  have hm:=congrArg (idxRed e) m;have hg:=congrArg (idxRed e) g0;have hw:=congrArg (idxRed e) w0
  simp only [map_mul,map_pow,map_ofNat,D,map_sub,E4,E6,M,G,W,red,pow_one,pow_zero,div_one] at hm hg hw
  refine ⟨?_,hm,hg,hw⟩
  change (algebraMap (PowerSeries k) (idxFrac k)) (PowerSeries.map i (PowerSeries.map f (PowerSeries.mk idxE4))) ≠ 0
  apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr;intro hz
  have h0 := congrArg (PowerSeries.coeff 0) hz
  simp [PowerSeries.coeff_map,idxE4] at h0
end
end V7
