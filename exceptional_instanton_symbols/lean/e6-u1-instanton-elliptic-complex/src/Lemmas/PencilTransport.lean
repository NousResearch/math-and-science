import Lemmas.PencilRealSlice
import Lemmas.FilteredChart
namespace E6InstantonComplex
noncomputable section
private def realChartLin (k : Fin 27) : V →ₗ[ℝ] ℂ where
  toFun := chartValue k
  map_add' x y := by unfold chartValue; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.add_apply,Complex.ofReal_add]; ring
  map_smul' c x := by change _ = (c:ℂ) * _; unfold chartValue; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.smul_apply, smul_eq_mul,Complex.ofReal_mul]; ring
def pencilTop : PencilC V →ₗ[ℂ] ℂ := LinearMap.liftBaseChange ℂ (realChartLin 0)
@[simp] theorem pencilTop_real (x : V) : pencilTop (pencilReal x) = chartValue 0 x := by change LinearMap.liftBaseChange ℂ _ (TensorProduct.tmul ℝ (1:ℂ) x) = _; simp [realChartLin]
def pencilAlpha : PencilC V := ((Real.sqrt 2 : ℂ)/2) • (pencilReal (eVec 0) + Complex.I • pencilReal (eVec 27))
private lemma zeroChart (x : V) : chartValue 0 x = ((x 0 : ℂ) - Complex.I * (x 27 : ℂ)) / (Real.sqrt 2 : ℂ) := by
  classical
  unfold chartValue
  rw [Finset.sum_eq_single 0]
  · simp [chartColumn]
  · intro j _ hj; simp [chartColumn,hj]
  · simp
@[simp] theorem pencilTop_alpha : pencilTop pencilAlpha = 1 := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  simp [pencilAlpha,zeroChart,eVec,smul_eq_mul]; field_simp; ring_nf; norm_num
structure GradedPencilBase where
  i : UChart →ₗ[ℂ] PencilC Q2
  h : PencilC Q3 →ₗ[ℂ] UChart
  inverse : h.comp ((pencilD pencilAlpha).comp i) = LinearMap.id
  flag : ℕ → Submodule ℂ UChart
  bottom : flag 0 = ⊥
  top : flag 7 = ⊤
  lower : ∀ z ∈ pencilTop.ker, ∀ j < 7, ∀ u ∈ flag (j+1), h (pencilD z (i u)) ∈ flag j
structure PencilAction where
  oneForm : PencilC V ≃ₗ[ℂ] PencilC V
  twoForm : PencilC Q2 ≃ₗ[ℂ] PencilC Q2
  threeForm : PencilC Q3 ≃ₗ[ℂ] PencilC Q3
  intertwine : ∀ z w, pencilD (oneForm z) (twoForm w) = threeForm (pencilD z w)
def PencilAction.thenDo (a b : PencilAction) : PencilAction where
  oneForm := a.oneForm.trans b.oneForm
  twoForm := a.twoForm.trans b.twoForm
  threeForm := a.threeForm.trans b.threeForm
  intertwine z w := by simp [a.intertwine,b.intertwine]
def PencilAction.trivial : PencilAction where
  oneForm := .refl _ _
  twoForm := .refl _ _
  threeForm := .refl _ _
  intertwine _ _ := rfl
lemma PencilAction.range_eq (a : PencilAction) (z : PencilC V) : (pencilD (a.oneForm z)).range = (pencilD z).range.map a.threeForm.toLinearMap := by
  ext y; constructor
  · rintro ⟨w,rfl⟩; use pencilD z (a.twoForm.symm w), ⟨_,rfl⟩; simpa using (a.intertwine z (a.twoForm.symm w)).symm
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩; exact ⟨_,a.intertwine z w⟩
/-- Transport the complex chart first; only then restrict its input to the frozen real slice. -/
theorem pencilOfGradedAction (k : Fin 27) (b : GradedPencilBase) (a : PencilAction) (c : ℂ) (_hc : c ≠ 0) (coord : ∀ x : V, chartValue k x = c * pencilTop (a.oneForm (pencilReal x))) (rank : ∀ x : V, Module.finrank ℝ (d2 x).range ≤ 1299) : Nonempty (PencilData k) := by
  let E : PencilC Q3 ≃ₗ[ℂ] YChart := LinearEquiv.ofFinrankEq _ _ (by simp [YChart,coordV,CIndex])
  let z : V →ₗ[ℝ] PencilC V := (a.oneForm.toLinearMap.restrictScalars ℝ).comp pencilReal
  let Dc := ((pencilD.restrictScalars ℝ).comp z)
  let raw : V →ₗ[ℝ] (UChart →ₗ[ℂ] PencilC Q3) := {
    toFun := fun x => (Dc x).comp b.i
    map_add' := by intros; simp [LinearMap.add_comp]
    map_smul' := by intros; simp [LinearMap.smul_comp] }
  let B := ((LinearMap.compRight ℂ E.toLinearMap).restrictScalars ℝ).comp raw
  let baseH := b.h.comp E.symm.toLinearMap
  let h := c • baseH
  let N := ((LinearMap.compRight ℂ h).restrictScalars ℝ).comp B - (realChartLin k).smulRight (LinearMap.id : Module.End ℂ UChart)
  have split (x : V) : h.comp (B x) = chartValue k x • LinearMap.id + N x := by change _ = chartValue k x • LinearMap.id + (h.comp (B x) - chartValue k x • LinearMap.id); abel
  have act (x : V) (u : UChart) : N x u = c • b.h (pencilD (z x - pencilTop (z x) • pencilAlpha) (b.i u)) := by
    have H := LinearMap.congr_fun b.inverse u
    change b.h (pencilD pencilAlpha (b.i u)) = u at H
    change c • b.h (E.symm (E (pencilD (z x) (b.i u)))) - chartValue k x • u = _
    rw [E.symm_apply_apply, coord]
    simp [map_sub,map_smul,H,smul_sub,smul_smul,z]
  have nil (x : V) : (N x)^7 = 0 := by
    apply pow_zero_of_lowering_flag _ _ b.flag b.bottom b.top
    intro j hj u hu; rw [act]; apply (b.flag j).smul_mem
    apply b.lower _ _ j hj u hu
    simp [LinearMap.mem_ker,smul_eq_mul]
  refine ⟨⟨B,N,h,((E.toLinearMap.comp a.threeForm.toLinearMap).restrictScalars ℝ).comp pencilReal,nil,split,?_⟩⟩
  intro x hx u
  have hr : Module.finrank ℂ (pencilD (z x)).range ≤ Module.finrank ℂ UChart := by
    change Module.finrank ℂ (pencilD (a.oneForm (pencilReal x))).range ≤ _
    rw [a.range_eq,a.threeForm.finrank_map_eq]
    simpa [UChart,coordV] using (pencilRealSlice x).2.trans (rank x)
  have H := range_eq_of_filtered_chart (pencilD (z x)) b.i (c • b.h) (chartValue k x) (N x) hx ⟨7,nil x⟩ (by apply LinearMap.ext; intro w; simpa [h,baseH,B,raw,Dc] using LinearMap.congr_fun (split x) w) hr
  change E (a.threeForm (pencilReal u)) ∈ (E.toLinearMap.comp ((pencilD (z x)).comp b.i)).range ↔ _
  rw [LinearMap.range_comp,H,Submodule.mem_map_equiv,E.symm_apply_apply]
  change a.threeForm (pencilReal u) ∈ (pencilD (a.oneForm (pencilReal x))).range ↔ _
  rw [a.range_eq,Submodule.mem_map_equiv,a.threeForm.symm_apply_apply]
  exact (pencilRealSlice x).1 u
end
end E6InstantonComplex
