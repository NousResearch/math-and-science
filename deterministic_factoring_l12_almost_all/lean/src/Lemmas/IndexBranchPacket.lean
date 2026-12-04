import Lemmas.IndexBranchCertificate
open UpperHalfPlane Polynomial
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
abbrev idxExc {p:ℕ} (h:0<p) := cuspBranchH h (Fin.last p)
def idxLaur {k:Type} [Field k] (A : PowerSeries k) : idxFrac k := (algebraMap _ _) A / ((algebraMap (PowerSeries k) (idxFrac k)) PowerSeries.X)
theorem idxBranchPacket {p:ℕ} [Fact p.Prime] {B:Subring ℂ} {k:Type} [Field k] (u:R6→+*B) (s:B) (e:B→+*k) (i:ZMod p→+*k) (f:R6→+*ZMod p) (hu:B.subtype.comp u=rc) (hs:(s:ℂ)=idxZeta p) (he:e s=1) (hef:e.comp u=i.comp f) (A:PowerSeries R6) (v:ℍ→ℂ) (ha : ∀ z, HasSum (fun n => rc (A.coeff n)*(Q z)^n) (Q z*v z)) : let hp := (Fact.out:p.Prime).pos; let L := idxLaur (PowerSeries.map i (PowerSeries.map f A)); ∃ (M N : idxLoc B) (T : Fin p → idxLoc B), (∀ z, idxAn B M z=v (idxExc hp z)) ∧ (∀ z, idxAn B N z=v (idxExc hp (idxExc hp z))) ∧ (∀ r z, idxAn B (T r) z=v (cuspBranchH hp r.castSucc (idxExc hp z))) ∧ idxRed e M=L^p ∧ idxRed e N=(L^p)^p ∧ ∀ r, idxRed e (T r)=L := by
  let hp := (Fact.out:p.Prime).pos
  let E := PowerSeries.expand (R:=B) p hp.ne'
  let U := PowerSeries.map u A
  let W := PowerSeries.map i (PowerSeries.map f A)
  let t := (algebraMap (PowerSeries k) (idxFrac k)) PowerSeries.X
  let y := (algebraMap (PowerSeries k) (idxFrac k)) W
  let V := fun z:ℍ => Q z*v z
  have hU : idxEval B U V := by intro z;apply (ha z).congr_fun;intro n;rw [PowerSeries.coeff_map,PowerSeries.coeff_map];exact congrArg (fun a => a*(Q z)^n) (DFunLike.congr_fun hu _)
  let b1 : idxPairs B := ⟨(E U,V ∘ idxExc hp),idxQExpansion hU p hp⟩
  let b2 : idxPairs B := ⟨(E (E U),V ∘ idxExc hp ∘ idxExc hp),idxQExpansion (idxQExpansion hU p hp) p hp⟩
  let r0 (r:Fin p) : idxPairs B := ⟨(PowerSeries.rescale (s^r.val) U,fun z => V (cuspBranchH hp r.castSucc (idxExc hp z))),idxQRotation hU p hp s hs r⟩
  let c (r:Fin p) : idxLoc B := (algebraMap _ _) (idxConst B (s^(p-r.val)))
  refine ⟨idxClear b1 p,idxClear b2 (p*p),fun r => c r * idxClear (r0 r) 1,?_,?_,?_,?_,?_,?_⟩
  · intro z;rw [idxAnClear];change Q (idxExc hp z) * _ / _ = _;rw [indexQlast];field_simp [Function.Periodic.qParam_ne_zero]
  · intro z;rw [idxAnClear];change Q (idxExc hp (idxExc hp z)) * _ / _ = _;rw [indexQlast,indexQlast,←pow_mul];field_simp [Function.Periodic.qParam_ne_zero];rfl
  · intro r z;rw [map_mul,Pi.mul_apply,idxAnClear,pow_one];have hc : idxAn B (c r) z=(s:ℂ)^(p-r.val) := by simp only [c,idxAn,idxLift,IsLocalization.Away.lift_eq];rfl
    rw [hc];change (s:ℂ)^_ * (Q (cuspBranchH hp r.castSucc (idxExc hp z)) * _ / _) = _;rw [idxRotQ,←hs]
    have hsp : (s:ℂ)^p=1 := hs ▸ (Complex.isPrimitiveRoot_exp p hp.ne').pow_eq_one
    field_simp [Function.Periodic.qParam_ne_zero];rw [←pow_add,Nat.sub_add_cancel r.isLt.le,hsp,one_mul]
  · rw [idxRedClear];change (algebraMap _ _) (PowerSeries.map e (E U)) / t^p = (y/t)^p
    rw [idxExpandRed e u i f hef A,idxMapSeries e u i f hef A,map_pow,div_pow]
  · rw [idxRedClear];change (algebraMap _ _) (PowerSeries.map e (E (E U))) / t^(p*p) = ((y/t)^p)^p
    rw [PowerSeries.map_expand,idxExpandRed e u i f hef A,map_pow,idxMapSeries e u i f hef A,←PowerSeries.map_expand,idxPSFrob,map_pow,map_pow,map_pow,div_pow,div_pow,pow_mul]
  · intro r;rw [map_mul,idxRedClear,pow_one];have hc : idxRed e (c r)=1 := by
      simp only [c,idxRed,idxLift,IsLocalization.Away.lift_eq];change (algebraMap _ _) (PowerSeries.map e (PowerSeries.C (s^_)))=1;rw [PowerSeries.map_C,map_pow,he,one_pow,map_one,map_one]
    rw [hc,one_mul];change (algebraMap _ _) (PowerSeries.map e (PowerSeries.rescale _ U))/t=y/t;rw [idxRescaleMap e s he,idxMapSeries e u i f hef A]
end
end V7
