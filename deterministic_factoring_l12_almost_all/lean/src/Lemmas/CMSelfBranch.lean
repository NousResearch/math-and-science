import Lemmas.CuspTransportT
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private def cmIdx {p : ℕ} [Fact p.Prime] (A c : ℤ) : Fin p := ⟨(-(A:ZMod p)/(c:ZMod p)).val, ZMod.val_lt _⟩
private lemma cmIdxVal {p : ℕ} [Fact p.Prime] (A c : ℤ) : ((cmIdx (p:=p) A c).val : ZMod p) = -(A:ZMod p)/(c:ZMod p) := ZMod.natCast_zmod_val _
/-- Factoring a determinant-p CM endomorphism through the translated branch, including its weight-two scalar. -/
theorem cmSelfBranch {p:ℕ} [Fact p.Prime] (A B c d : ℤ) (hd : A*d-B*c=p) (hc : (c:ZMod p)≠0) (z : ℍ) (hz : (c*(z:ℂ)+d)*z = A*(z:ℂ)+B) : ∃ i : Fin p, jp (branch p i.castSucc z) = jp z ∧ cuspRoot p i.castSucc z = (c*(z:ℂ)+d)^2*(jp z*(jp z-1728)) ∧ (i.val:ZMod p) = -(A:ZMod p)/(c:ZMod p) := by
  let i := cmIdx (p:=p) A c
  have hdet : (A:ZMod p)*d-B*c=0 := by exact_mod_cast (show ((A*d-B*c:ℤ):ZMod p)=0 by rw [hd]; simp)
  have he : (i.val:ZMod p)*c = -(A:ZMod p) := by change ((cmIdx (p:=p) A c).val:ZMod p)*c = _; rw [cmIdxVal]; field_simp
  have he₂ : (B:ZMod p)+(i.val:ZMod p)*d=0 := by
    apply (mul_left_inj' hc).mp
    linear_combination d*he - hdet
  obtain ⟨a,ha⟩ : (p:ℤ) ∣ A+(i.val:ℤ)*c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [he]; ring)
  obtain ⟨b,hb⟩ : (p:ℤ) ∣ B+(i.val:ℤ)*d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact he₂)
  let U : SL(2,ℤ) := ⟨!![a,b;c,d], by rw [Matrix.det_fin_two_of]; apply mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero); linear_combination -d*ha+c*hb+hd⟩
  have hp0 := (Fact.out : Nat.Prime p).pos
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have den : cuspDen U z = c*(z:ℂ)+d := rfl
  have hne : c*(z:ℂ)+d ≠ 0 := by
    have := denom_ne_zero ((Matrix.SpecialLinearGroup.mapGL ℝ) U) z
    simpa [← den,cuspDen,denom,Matrix.SpecialLinearGroup.mapGL] using this
  have haC : (A:ℂ)+i.val*c=p*(a:ℂ) := by exact_mod_cast ha
  have hbC : (B:ℂ)+i.val*d=p*(b:ℂ) := by exact_mod_cast hb
  have act : branch p i.castSucc z = ((U • z : ℍ):ℂ) := by
    change (cuspBranchH hp0 i.castSucc z:ℂ) = _
    rw [cuspBHCast,specialLinearGroup_apply]
    change ((z:ℂ)+i.val)/p = (a*(z:ℂ)+b)/(c*(z:ℂ)+d)
    apply (div_eq_div_iff hpC hne).mpr
    linear_combination hz + (z:ℂ)*haC + hbC
  refine ⟨i,act ▸ (cuspWeightLaws U z).1, ?_,cmIdxVal A c⟩
  unfold cuspRoot; rw [act,(cuspWeightLaws U z).2.2,den]
  simp only [Fin.val_castSucc,ite_eq_right i.isLt.ne,mul_one]
  change _ = _^2*(jInv (aa z) (bb z)*(jInv (aa z) (bb z)-1728))
  rw [←weightIdentity (aa z) (bb z) (latticeCoordinate _ z.im_pos).1]
  ring
end
end V7
