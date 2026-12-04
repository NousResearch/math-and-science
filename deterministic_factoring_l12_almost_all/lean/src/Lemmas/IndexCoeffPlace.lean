import Lemmas.IndexProductMonic
import Lemmas.CMCommonPlace
open Polynomial
namespace V7
noncomputable section
private theorem rootRed {A k : Type*} [CommRing A] [Field k] (p : ℕ) [Fact p.Prime] (i : ZMod p →+* k) (e:A →+* k) (s:A) (hs : s^p=1) : e s=1 := by
  letI : CharP k p := charP_of_injective_ringHom i.injective p
  have hsp : (e s-1)^p=0 := by rw [sub_pow_char,one_pow,←map_pow,hs,map_one,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsp)
lemma indexCoeffPlace (p : ℕ) [Fact p.Prime] (hp : 3<p) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) : ∃ (B : Subring ℂ) (u : R6 →+* B) (s : B) (k : Type) (_ : Field k) (e : B →+* k) (i : ZMod p →+* k) (f : R6 →+* ZMod p), B.subtype.comp u = rc ∧ (s:ℂ)=ζ ∧ e s=1 ∧ e.comp u=i.comp f := by
  letI : Algebra R6 ℂ := rc.toAlgebra
  let B := Algebra.adjoin R6 ({ζ}:Set ℂ)
  have hpos := (Fact.out : p.Prime).pos
  let s : B := ⟨ζ,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let _ : Algebra.IsIntegral R6 B := Algebra.IsIntegral.adjoin (by intro x hx;rw [Set.mem_singleton_iff.mp hx];exact ⟨X^p-1,monic_X_pow_sub_C (1:R6) hpos.ne',by simp [hζ.pow_eq_one]⟩)
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 3).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hp6 : IsUnit ((Int.castRingHom (ZMod p)) 6) := by rw [map_ofNat,isUnit_iff_ne_zero];convert mul_ne_zero h2 h3 using 1;norm_num
  let f : R6 →+* ZMod p := IsLocalization.Away.lift (6:ℤ) hp6
  have hf : Function.Surjective f := fun y => ⟨(y.val:R6),by simp⟩
  have hu : Function.Injective (algebraMap R6 B) := fun x y h => indexRcInj (congrArg Subtype.val h)
  obtain ⟨Q,hQ,i,hi⟩ := cmCommonPlace (B:=B) hu f hf
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let e := Ideal.Quotient.mk Q
  have hs : s^p = 1 := Subtype.ext hζ.pow_eq_one
  exact ⟨B.toSubring,algebraMap R6 B,s,B ⧸ Q,inferInstance,e,i,f,rfl,rfl,rootRed p i e s hs,hi.symm⟩
end
end V7
