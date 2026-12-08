import Lemmas.WedgeGramMatrix
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 8000
def WGIntQuartic : Prop := let M := wgMatrixInt; M * (((6:ℤ) • M - ((5*3456:ℤ) • 1)) * ((27:ℤ) • M - ((29*3456:ℤ) • 1)) * ((3:ℤ) • M - ((5*3456:ℤ) • 1))) = 0
attribute [local irreducible] wgC wgMatrixInt wgBasis
private lemma wgLift (a : ℤ) (M : Matrix WGLabel WGLabel ℤ) : wgCast (a • M) = (a:ℝ) • wgCast M := by rw [map_zsmul]; exact_mod_cast rfl
private lemma wgScaleFactor (M : Matrix WGLabel WGLabel ℝ) (a b : ℝ) : a • ((1/3456:ℝ) • M) - b • 1 = (1/3456:ℝ) • (a • M - (b*3456) • 1) := by simp only [smul_sub,smul_smul]; congr 1 <;> congr 1 <;> ring
theorem wgQuartic_of_integer (hg : WGGramOK) (h : WGIntQuartic) : wgC * wgP wgC = 0 := by
  have hh := congrArg wgCast h
  simp only [map_mul,map_sub,map_one,map_zero,wgLift,Int.cast_mul,Int.cast_ofNat] at hh
  apply (LinearMap.toMatrixAlgEquiv (wgBasis hg)).injective
  change (LinearMap.toMatrixAlgEquiv (wgBasis hg)) (wgC * (((6:ℝ) • wgC - (5:ℝ) • 1) * ((27:ℝ) • wgC - (29:ℝ) • 1) * ((3:ℝ) • wgC - (5:ℝ) • 1))) = _
  simp only [map_mul,map_sub,map_one,map_smul,map_zero,wgToMatrix hg]
  rw [wgScaleFactor _ 6 5,wgScaleFactor _ 27 29,wgScaleFactor _ 3 5]
  simp only [smul_mul_assoc,mul_smul_comm,hh,smul_zero]
end
end E6InstantonComplex
