import Lemmas.CuspRotatedSeries
import Lemmas.IndexProductLimit
open UpperHalfPlane Filter Polynomial
open scoped Topology
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
abbrev idxEval (B : Subring ℂ) (A : PowerSeries B) (v : ℍ → ℂ) := ∀ z, HasSum (fun n => (PowerSeries.map B.subtype A).coeff n * (Q z)^n) (v z)
def idxPairs (B : Subring ℂ) : Subring (PowerSeries B × (ℍ → ℂ)) where
  carrier := {u | idxEval B u.1 u.2}
  zero_mem' := by intro z;simp
  one_mem' := by
    intro z;change HasSum (fun n => (PowerSeries.map _ 1).coeff n * (Q z)^n) 1
    rw [map_one]; apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
    intro n;rw [PowerSeries.coeff_one];split_ifs <;> simp_all
  add_mem' := by intro a b ha hb z;apply ((ha z).add (hb z)).congr_fun;intro n;simp [add_mul]
  neg_mem' := by intro a ha z;apply (ha z).neg.congr_fun;intro n;simp
  mul_mem' := by intro a b ha hb z;change HasSum (fun n => (PowerSeries.map B.subtype (a.1*b.1)).coeff n*(Q z)^n) (a.2 z*b.2 z);rw [map_mul];exact cuspCauchyProduct (ha z) (hb z)
def idxFun (B: Subring ℂ) : idxPairs B →+* (ℍ → ℂ) := (RingHom.snd _ _).comp (idxPairs B).subtype
def idxSeries (B: Subring ℂ) : idxPairs B →+* PowerSeries B := (RingHom.fst _ _).comp (idxPairs B).subtype
lemma idxFun_inj (B : Subring ℂ) : Function.Injective (idxFun B) := by
  apply (injective_iff_map_eq_zero _).mpr;intro A h
  have hs (z:ℍ) := A.property z
  have hz : (A:PowerSeries B × (ℍ → ℂ)).2 = 0 := h
  rw [hz] at hs
  have hcoeff : ∀ n, ((PowerSeries.map B.subtype A.val.1).coeff n) = 0 := by
    intro n;induction n using Nat.strong_induction_on with
    | h n ih =>
      have ht (z : ℍ) : HasSum (fun k => (PowerSeries.map B.subtype A.val.1).coeff (k+n) * (Q z)^k) 0 := by
        let q := Q z
        have hq : q ≠ 0 := Function.Periodic.qParam_ne_zero _
        have htail := (hasSum_nat_add_iff' n).mpr (hs z)
        have hsum : ∑ i ∈ Finset.range n, (PowerSeries.map B.subtype A.val.1).coeff i * q^i = 0 := Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.mp hi),zero_mul])
        change HasSum (fun k => _ *q^(k+n)) (0 - ∑ i ∈ Finset.range n, _*q^i) at htail
        rw [hsum,sub_zero] at htail
        have hdiv := htail.div_const (q^n)
        rw [zero_div] at hdiv;apply hdiv.congr_fun;intro k; change _ * q^k = (_ * q^(k+n)) / q^n; rw [pow_add];field_simp
      have hl := tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (c:= fun k => (PowerSeries.map B.subtype A.val.1).coeff (k+n)) (f:=fun _ => 0) (by norm_num) ht
      have hl' : Tendsto (fun _ : ℍ => (0:ℂ)) atImInfty (𝓝 0) := tendsto_const_nhds
      simpa using tendsto_nhds_unique hl hl'
  apply Subtype.ext;apply Prod.ext _ hz
  apply PowerSeries.ext;intro n;apply Subtype.ext;simpa using hcoeff n
def idxX (B : Subring ℂ) : idxPairs B := ⟨(PowerSeries.X,Q),by
  intro z;rw [show PowerSeries.map B.subtype PowerSeries.X = PowerSeries.X from PowerSeries.map_X _]; apply (hasSum_ite_eq (1:ℕ) (Q z)).congr_fun;intro n;rw [PowerSeries.coeff_X];split_ifs <;> simp_all⟩
def idxConst (B : Subring ℂ) : B →+* idxPairs B := ((PowerSeries.C (R:=B)).prod ((RingHom.pi (fun _ : ℍ => B.subtype)))).codRestrict (idxPairs B) (by
  intro b z;change HasSum (fun n => (PowerSeries.map B.subtype (PowerSeries.C b)).coeff n * (Q z)^n) (b:ℂ);rw [PowerSeries.map_C];apply (hasSum_ite_eq (0:ℕ) (b:ℂ)).congr_fun; intro n;rw [PowerSeries.coeff_C];split_ifs <;> simp_all)
def idxL (B : Subring ℂ) := Localization.Away (idxX B)
abbrev idxLoc (B : Subring ℂ) := Localization.Away (idxX B)
def idxLift {R : Type*} [CommRing R] {B:Subring ℂ} (e:idxPairs B →+* R) (h:IsUnit (e (idxX B))) : idxLoc B →+* R := IsLocalization.Away.lift (idxX B) h
lemma idxLiftInj {R:Type*} [CommRing R] {B:Subring ℂ} (e:idxPairs B →+* R) (h:IsUnit (e (idxX B))) (hi:Function.Injective e) : Function.Injective (idxLift e h) := by
  apply (injective_iff_map_eq_zero _).mpr; intro a ha
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (idxX B) a
  have hh := congrArg (idxLift e h) hb
  rw [map_mul,ha,zero_mul,show idxLift e h ((algebraMap _ _) b) = e b from IsLocalization.Away.lift_eq _ h b] at hh
  have hb' : b=0 := hi (hh.symm.trans (map_zero e).symm)
  rw [hb',map_zero] at hb
  exact (IsLocalization.Away.algebraMap_isUnit (S:=idxLoc B) (idxX B)).pow n |>.mul_left_eq_zero.mp hb
end
end V7
