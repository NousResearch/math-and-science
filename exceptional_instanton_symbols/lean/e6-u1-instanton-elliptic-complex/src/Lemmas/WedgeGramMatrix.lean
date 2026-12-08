import Lemmas.WedgeGramInteger
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 8000
def wgCoord (u : WGLabel) : WGDomain →ₗ[ℝ] ℝ := (tfScale u.1)⁻¹ • ((innerₛₗ ℝ (tfDual u.2)).comp (LinearMap.proj u.1))
lemma wgCoord_apply (u : WGLabel) (z : WGDomain) : wgCoord u z = (tfScale u.1)⁻¹ * inner ℝ (z u.1) (tfDual u.2) := by change _ * inner ℝ (tfDual u.2) (z u.1) = _; rw [real_inner_comm]
lemma wgCoord_axis (hg : WGGramOK) (u v : WGLabel) : wgCoord u (wgAxis v) = if u=v then 1 else 0 := by
  rw [wgCoord_apply]; simp only [wgAxis,Pi.smul_apply,Pi.single_apply]
  by_cases h : u.1=v.1
  · simp only [h,ite_true,real_inner_smul_left (tfPrimal v.2) (tfDual u.2) (tfScale v.1),tfBiorth_of_gram hg]; by_cases hh : u.2=v.2
    · simp [Prod.ext h hh,wgScale_ne]
    · simp [hh,show u ≠ v from fun h' => hh (congrArg Prod.snd h')]
  · simp [h,show u ≠ v from fun h' => h (congrArg Prod.fst h')]
attribute [local irreducible] wgCoord wgAxis wgC e6u1Subspace tfPrimal tfDual
lemma wgIndependent (hg : WGGramOK) : LinearIndependent ℝ wgAxis := Fintype.linearIndependent_iff.mpr (by
  intro c hc u
  have he : wgCoord u (∑ i, c i • wgAxis i) = 0 := by rw [hc,map_zero]
  simpa only [map_sum,map_smul,wgCoord_axis hg,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using he)
def wgBasis (hg : WGGramOK) : Module.Basis WGLabel ℝ WGDomain := basisOfLinearIndependentOfCardEqFinrank (wgIndependent hg) (by rw [Module.finrank_pi_fintype,albertRanks.2]; norm_num [WGLabel,TFLabel])
lemma wgBasis_apply (hg : WGGramOK) (u : WGLabel) : wgBasis hg u = wgAxis u := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) u
lemma wgRepr (hg : WGGramOK) (z : WGDomain) (u : WGLabel) : (wgBasis hg).repr z u = wgCoord u z := by
  have h : wgCoord u (∑ i, (wgBasis hg).repr z i • wgBasis hg i) = wgCoord u z := by rw [(wgBasis hg).sum_repr z]
  simpa only [map_sum,map_smul,wgBasis_apply,wgCoord_axis hg,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using h
abbrev wgCast : Matrix WGLabel WGLabel ℤ →+* Matrix WGLabel WGLabel ℝ := (Int.castRingHom ℝ).mapMatrix
theorem wgToMatrix (hg : WGGramOK) : LinearMap.toMatrixAlgEquiv (wgBasis hg) wgC = (1/3456:ℝ) • wgCast wgMatrixInt := by
  ext u v; change (LinearMap.toMatrix (wgBasis hg) (wgBasis hg) wgC) u v = _
  rw [LinearMap.toMatrix_apply,wgRepr,wgBasis_apply,wgCoord_apply,wgScaledEntry hg]
  change (tfScale u.1)⁻¹ * (tfScale u.1 / 3456 * (wgMatrixInt u v : ℝ)) = 1/3456 * (wgMatrixInt u v : ℝ); field_simp [wgScale_ne]
end
end E6InstantonComplex
