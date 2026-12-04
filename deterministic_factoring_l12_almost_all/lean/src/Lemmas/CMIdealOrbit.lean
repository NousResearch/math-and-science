import Lemmas.CMSelfBranch
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
/-- Separation only on the open height-one horoball, weaker than global j-orbit separation. -/
def CMHighSeparation : Prop := ∀ z w : ℍ, 1 < z.im → 1 < w.im → jp z = jp w → ∃ γ : SL(2,ℤ), γ • z = w
private theorem cmHighOrbit {z w : ℍ} (hz : 1 < z.im) (hw : 1 < w.im) (g : SL(2,ℤ)) (hg : g • z = w) : z.im = w.im := by
  subst w
  by_cases hc : g 1 0 = 0
  · obtain ⟨n,h⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    rw [h,ModularGroup.im_T_zpow_smul]
  have he := ModularGroup.im_smul_eq_div_normSq g z
  have hd : denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)) (z:ℂ) = cuspDen g z := by simp [denom,cuspDen]
  rw [hd] at he
  have hm : (cuspDen g z).im = (g 1 0:ℝ) * z.im := by simp [cuspDen,Complex.mul_im]
  have hn : (1:ℝ) ≤ (g 1 0:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (g 1 0)^2 by rcases lt_or_gt_of_ne hc with h|h <;> nlinarith)
  have hL : z.im < Complex.normSq (cuspDen g z) := by
    rw [Complex.normSq_apply,hm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg z.im), sq_nonneg (cuspDen g z).re, mul_pos z.im_pos (sub_pos.mpr hz)]
  have := (div_lt_one (lt_trans z.im_pos hL)).mpr hL
  linarith
/-- Distinct small positive norms yield distinct modular orbits, with no restriction on the chosen integral root lifts. -/
theorem cmIdealOrbit {β : ℂ} {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (hs : (l:ℝ) < β.im) (hs' : (m:ℝ) < β.im) (r s : ℤ) (z w : ℍ) (hz : (z:ℂ)=(β-r)/l) (hw : (w:ℂ)=(β-s)/m) (g : SL(2,ℤ)) (hg : g • z=w) : l=m := by
  have hi : z.im=β.im/l := by change (z:ℂ).im=_; rw [hz]; simp [Complex.div_natCast_im]
  have hi' : w.im=β.im/m := by change (w:ℂ).im=_; rw [hw]; simp [Complex.div_natCast_im]
  have hL : (0:ℝ) < l := by exact_mod_cast hl
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have h := cmHighOrbit (hi ▸ ((one_lt_div hL).mpr hs)) (hi' ▸ ((one_lt_div hM).mpr hs')) g hg
  rw [hi,hi'] at h
  have H := (div_eq_div_iff hL.ne' hM.ne').mp h
  exact_mod_cast (mul_left_cancel₀ (lt_trans hL hs).ne' H).symm
end
end V7
