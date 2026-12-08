import Lemmas.PencilRows
open TensorProduct
namespace E6InstantonComplex
noncomputable section
abbrev PencilC (E : Type*) [AddCommGroup E] [Module ℝ E] := ℂ ⊗[ℝ] E
def pencilReal {E : Type*} [AddCommGroup E] [Module ℝ E] : E →ₗ[ℝ] PencilC E := TensorProduct.mk ℝ ℂ E 1
private def tensorRe (E : Type*) [AddCommGroup E] [Module ℝ E] : PencilC E →ₗ[ℝ] E := (TensorProduct.lid ℝ E).toLinearMap.comp (TensorProduct.map Complex.reLm LinearMap.id)
private lemma tensorRe_tmul {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℂ) (v : E) : tensorRe E (a ⊗ₜ[ℝ] v) = a.re • v := by simp [tensorRe]
private theorem descendRange {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (u : F) : pencilReal u ∈ (f.baseChange ℂ).range ↔ u ∈ f.range := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨tensorRe E v, ?_⟩
    have he (z : PencilC E) : f (tensorRe E z) = tensorRe F (f.baseChange ℂ z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a v => simp [tensorRe_tmul]
      | add v w hv hw => simp [hv,hw]
    rw [he, hv]; change tensorRe F ((1 : ℂ) ⊗ₜ[ℝ] u) = u; simp [tensorRe_tmul]
  · rintro ⟨v,rfl⟩; exact ⟨pencilReal v,LinearMap.baseChange_tmul f 1 v⟩
private theorem rankBaseBound {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) : Module.finrank ℂ (f.baseChange ℂ).range ≤ Module.finrank ℝ f.range := by
  have hf : f = f.range.subtype.comp f.rangeRestrict := rfl
  conv_lhs => rw [hf,LinearMap.baseChange_comp]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (by simpa using (f.range.subtype.baseChange ℂ).finrank_range_le)
private def pencilAxis (w : Q2) : V →ₗ[ℝ] Form 3 where
  toFun x := wedge1 x (w : Form 2)
  map_add' x y := by ext t; simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext t; simp [wedge1,Finset.mul_sum,mul_left_comm,mul_assoc]
private def d2Family : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Q3) where
  toFun := d2
  map_add' x y := by ext1 w; exact congrArg Q3.orthogonalProjectionOnto ((pencilAxis w).map_add x y) |>.trans (map_add _ _ _)
  map_smul' c x := by ext1 w; exact congrArg Q3.orthogonalProjectionOnto ((pencilAxis w).map_smul c x) |>.trans (map_smul _ _ _)
def pencilD : PencilC V →ₗ[ℂ] (PencilC Q2 →ₗ[ℂ] PencilC Q3) := LinearMap.liftBaseChange ℂ ((LinearMap.baseChangeHom ℝ ℂ Q2 Q3).comp d2Family)
@[simp] theorem pencilD_real (x : V) : pencilD (pencilReal x) = (d2 x).baseChange ℂ := by change LinearMap.liftBaseChange ℂ _ ((1:ℂ) ⊗ₜ[ℝ] x) = _; simp [d2Family]
theorem pencilRealSlice (x : V) : (∀ u : Q3, pencilReal u ∈ (pencilD (pencilReal x)).range ↔ u ∈ (d2 x).range) ∧ Module.finrank ℂ (pencilD (pencilReal x)).range ≤ Module.finrank ℝ (d2 x).range := by rw [pencilD_real]; exact ⟨descendRange _,rankBaseBound _⟩
end
end E6InstantonComplex
