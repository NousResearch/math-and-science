import Lemmas.CuspProductAssembly
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
def cuspDen (γ : SL(2,ℤ)) (z : ℍ) : ℂ := ((γ 1 0 : ℤ):ℂ)*z+((γ 1 1 : ℤ):ℂ)
private lemma wt {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) (z : ℍ) : f (γ • z) = cuspDen γ z ^ k * f z := by
  have h := SlashInvariantForm.slash_action_eqn' (Γ:=𝒮ℒ) f (γ:=(Matrix.SpecialLinearGroup.mapGL ℝ) γ) ⟨γ,rfl⟩ z
  simpa [cuspDen,Matrix.SpecialLinearGroup.mapGL] using h
private lemma den_ne (γ : SL(2,ℤ)) (z : ℍ) : cuspDen γ z ≠ 0 := by
  have := denom_ne_zero ((Matrix.SpecialLinearGroup.mapGL ℝ) γ) z
  simpa [cuspDen,denom,Matrix.SpecialLinearGroup.mapGL] using this
private lemma data_wt (γ : SL(2,ℤ)) (z : ℍ) : aa (γ • z : ℍ) = cuspDen γ z ^ 4 * aa z ∧ bb (γ • z : ℍ) = cuspDen γ z ^ 6 * bb z := by
  rw [aa_eq_neg_E₄_div,aa_eq_neg_E₄_div,bb_eq_E₆_div,bb_eq_E₆_div,wt E₄,wt E₆]
  norm_num; constructor <;> ring
theorem cuspWeightLaws (γ : SL(2,ℤ)) (z : ℍ) : jp (γ • z : ℍ) = jp z ∧ w (aa (γ • z : ℍ)) (bb (γ • z : ℍ)) = w (aa z) (bb z) / cuspDen γ z ^ 2 ∧ g (aa (γ • z : ℍ)) (bb (γ • z : ℍ)) = cuspDen γ z ^ 2 * g (aa z) (bb z) := by
  obtain ⟨hA,hB⟩ := data_wt γ z
  have h := den_ne γ z
  have hd : disc (aa (γ • z : ℍ)) (bb (γ • z : ℍ)) = cuspDen γ z ^ 12 * disc (aa z) (bb z) := by rw [hA,hB]; unfold disc; ring
  unfold jp jInv w g
  rw [hd,hA,hB]
  have hd' := (latticeCoordinate (z:ℂ) z.im_pos).1
  constructor
  · field_simp [h,hd']
  constructor <;> field_simp [h,hd']
end
end V7
