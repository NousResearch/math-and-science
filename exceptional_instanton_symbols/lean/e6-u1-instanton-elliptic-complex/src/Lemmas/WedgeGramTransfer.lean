import Lemmas.Frozen
import Lemmas.CubicSynthesis
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 8000
abbrev WGDomain := Fin 54 → e6u1Subspace
def wedgeGramSlice (i : Fin 54) : e6u1Subspace →ₗ[ℝ] W3 :=
  ((wedge1 (eVec i)).comp e6u1Subspace.subtype).codRestrict W3 fun v =>
    Submodule.subset_span ⟨eVec i,v,v.property,rfl⟩
def wedgeGramFrame : Module.End ℝ W3 := ∑ i, (wedgeGramSlice i).comp (wedgeGramSlice i).adjoint
def wgSynthesis : WGDomain →ₗ[ℝ] W3 := ∑ i, (wedgeGramSlice i).comp (LinearMap.proj i)
lemma wgSyn_apply (u : WGDomain) : wgSynthesis u = ∑ i, wedgeGramSlice i (u i) := by simp [wgSynthesis]
lemma wgSyn_surj : Function.Surjective wgSynthesis := by
  intro y
  obtain ⟨u,hu⟩ : (y : Form 3) ∈ (cubicSynthesis e6u1Subspace).range := (cubicSynthesis_range e6u1Subspace).symm ▸ y.property
  refine ⟨u, Subtype.ext ?_⟩
  rw [wgSyn_apply,Submodule.coe_sum]; change (∑ i, wedge1 (eVec i) ((u i) : Form 2)) = (y : Form 3); simpa [cubicSynthesis, LinearMap.sum_apply] using hu
def wgAnalysis : W3 →ₗ[ℝ] WGDomain := LinearMap.pi fun i => (wedgeGramSlice i).adjoint
def wgC : Module.End ℝ WGDomain := wgAnalysis.comp wgSynthesis
lemma wgFrame_eq : wedgeGramFrame = wgSynthesis.comp wgAnalysis := by ext1 y; simp [wedgeGramFrame,LinearMap.sum_apply,wgSyn_apply,wgAnalysis]
def wgP {X : Type*} [AddCommGroup X] [Module ℝ X] (T : Module.End ℝ X) := ((6:ℝ) • T - (5:ℝ) • LinearMap.id) * ((27:ℝ) • T - (29:ℝ) • LinearMap.id) * ((3:ℝ) • T - (5:ℝ) • LinearMap.id)
def WedgeFrameIdentity := wgP wedgeGramFrame = 0
lemma wgInter (x : WGDomain) : wedgeGramFrame (wgSynthesis x) = wgSynthesis (wgC x) := by rw [wgFrame_eq]; rfl
lemma wgKer (v : WGDomain) (h : wgC v = 0) : wgSynthesis v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  conv_lhs => arg 2; rw [wgSyn_apply]
  rw [sum_inner]; apply Finset.sum_eq_zero; intro i _
  rw [← LinearMap.adjoint_inner_right]; change inner ℝ (v i) (wgC v i) = 0; simp [h]
private lemma poly_transport {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y] (C : Module.End ℝ X) (T : Module.End ℝ Y) (S : X →ₗ[ℝ] Y) (ht : ∀ x, T (S x) = S (C x)) (x : X) : wgP T (S x) = S (wgP C x) := by
  have hf (a b : ℝ) (u : X) : ((a • T - b • LinearMap.id : Module.End ℝ Y) (S u)) = S ((a • C - b • LinearMap.id : Module.End ℝ X) u) := by simp [ht]
  simp only [wgP,Module.End.mul_apply]; rw [hf 3 5 x,hf 27 29 _,hf 6 5 _]
attribute [local irreducible] wedgeGramFrame wgSynthesis wgC e6u1Subspace W3
set_option maxHeartbeats 1000000 in
theorem wgFrame_of_quartic (h : wgC * wgP wgC = 0) : WedgeFrameIdentity := by
  apply LinearMap.ext; intro z; obtain ⟨x,rfl⟩ := wgSyn_surj z
  have hx := LinearMap.congr_fun h x
  simp only [Module.End.mul_apply,LinearMap.zero_apply] at hx
  change (wgP wedgeGramFrame) (wgSynthesis x) = 0
  rw [poly_transport wgC wedgeGramFrame wgSynthesis wgInter x]
  exact wgKer (wgP wgC x) hx
end
end E6InstantonComplex
