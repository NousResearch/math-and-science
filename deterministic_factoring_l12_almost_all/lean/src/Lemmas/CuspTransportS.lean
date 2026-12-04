import Lemmas.CuspTransportT
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private def sf {K : Type*} [Field K] [DecidableEq K] : Option K → Option K | none => some 0 | some v => if v=0 then none else some (-v⁻¹)
private lemma sf_inv {K : Type*} [Field K] [DecidableEq K] : Function.Involutive (sf (K:=K)) := by intro x; cases x with | none => simp [sf] | some v => by_cases hv:v=0 <;> simp [sf,hv]
private def vf (p : ℕ) [NeZero p] : Fin p ≃ ZMod p := {toFun:=fun i => (i.val:ZMod p),invFun:=fun v => ⟨v.val,v.val_lt⟩,left_inv:=fun i=> Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]),right_inv:=fun v=>ZMod.natCast_zmod_val v}
private def se (p:ℕ) [Fact p.Prime] : Equiv.Perm (Fin (p+1)) := let e:=finSuccEquivLast.trans (Equiv.optionCongr (vf p)); e.trans ((sf_inv.toPerm sf).trans e.symm)
private lemma sube (p:ℕ) [Fact p.Prime] (i : Fin (p+1)) : se p i = finSuccEquivLast.symm (Option.map (vf p).symm (sf (Option.map (vf p) (finSuccEquivLast i)))) := rfl
private lemma se_last (p:ℕ) [Fact p.Prime] : se p (Fin.last p) = (0:Fin p).castSucc := by
  rw [sube,finSuccEquivLast_last]; change finSuccEquivLast.symm (some ⟨_,_⟩) = _; rw [finSuccEquivLast_symm_some]; congr 1; apply Fin.ext; simp
private lemma se_nonzero (p:ℕ) [Fact p.Prime] (i:Fin p) (hi:(i.val:ZMod p)≠0) : let j : Fin p := ⟨(-((i.val:ZMod p)⁻¹)).val, ZMod.val_lt _⟩; se p i.castSucc = j.castSucc := by
  rw [sube,finSuccEquivLast_castSucc]; simp only [Option.map_some,show vf p i = (i.val:ZMod p) from rfl,sf,ite_eq_right hi,finSuccEquivLast_symm_some]; rfl
private lemma se_zero (p:ℕ) [Fact p.Prime] : se p (0:Fin p).castSucc = Fin.last p := by
  rw [sube,finSuccEquivLast_castSucc]; simp [vf,sf]
private lemma denS (z:ℍ) : cuspDen ModularGroup.S z = z := by simp [cuspDen,ModularGroup.coe_S]
private lemma coeS (z:ℍ) : ((ModularGroup.S • z : ℍ):ℂ) = -(z:ℂ)⁻¹ := by rw [modular_S_smul];simp
private lemma nonzeroCase {p:ℕ} [Fact p.Prime] (hp:0<p) (i j : Fin p) (hi:(i.val:ZMod p)≠0) (hj : (j.val:ZMod p) = -(i.val:ZMod p)⁻¹) (z : ℍ) : ∃ U : SL(2,ℤ), cuspBranchH hp i.castSucc (ModularGroup.S • z) = U • cuspBranchH hp j.castSucc z ∧ cuspDen U (cuspBranchH hp j.castSucc z) * cuspIdxDen p j.castSucc = cuspIdxDen p i.castSucc * cuspDen ModularGroup.S z := by
  have hd : (p:ℤ) ∣ (i.val:ℤ)*j.val+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hj]; simp [hi]
  obtain ⟨b,hb⟩ := hd
  let U : SL(2,ℤ) := ⟨!![(i.val:ℤ),-b;(p:ℤ),-(j.val:ℤ)], by rw [Matrix.det_fin_two_of];linear_combination -hb⟩
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hbC : (i.val:ℂ)*j.val+1=(p:ℂ)*b := by exact_mod_cast hb
  have hu : cuspDen U (cuspBranchH hp j.castSucc z) = z := by
    change (p:ℂ)*(cuspBranchH hp j.castSucc z : ℂ) + ↑(-(j.val:ℤ)) = _
    rw [cuspBHCast];push_cast;field_simp;ring
  refine ⟨U, ?_, ?_⟩
  · apply UpperHalfPlane.ext
    rw [cuspBHCast,coeS,specialLinearGroup_apply]
    change (-(z:ℂ)⁻¹ + i.val) / p = (((i.val:ℤ):ℂ)*(cuspBranchH hp j.castSucc z : ℂ) + ↑(-b)) / cuspDen U (cuspBranchH hp j.castSucc z)
    rw [hu,cuspBHCast]; push_cast
    field_simp [hpC,UpperHalfPlane.ne_zero z]
    linear_combination -hbC
  · rw [hu,denS]; simp [cuspIdxDen,i.isLt.ne,j.isLt.ne,mul_comm]
theorem cuspTransportS (p : ℕ) [Fact p.Prime] (hp : 3 < p) : cuspTransport p (by omega) ModularGroup.S := by
  have hp0 : 0 < p := by omega
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  refine ⟨se p, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro z; refine ⟨ModularGroup.S, ?_, ?_⟩
    · apply UpperHalfPlane.ext; rw [se_last,cuspBHLast,coeS,coeS,cuspBHCast]; simp [div_eq_mul_inv]
    · rw [se_last,denS,denS,cuspBHCast]; simp [cuspIdxDen,hp0.ne,hpC]
  | cast i =>
    intro z
    by_cases h : i=0
    · subst i; refine ⟨ModularGroup.S, ?_, ?_⟩
      · apply UpperHalfPlane.ext; rw [se_zero,cuspBHCast,coeS,coeS,cuspBHLast]; simp [div_eq_mul_inv]
      · rw [se_zero,denS,denS,cuspBHLast]; simp [cuspIdxDen,hp0.ne]
    · have h' : (i.val:ZMod p) ≠ 0 := by intro hx; have hval:=congrArg ZMod.val hx; simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt] at hval; exact h hval
      rw [se_nonzero p i h']; exact nonzeroCase hp0 i _ h' (ZMod.natCast_zmod_val _) z
end
end V7
