import Lemmas.TraceDEntries
namespace E6InstantonComplex
set_option maxRecDepth 7000
abbrev TFMat := Matrix TFPos TFPos ℤ
def tfZ : TFMat := tfDZ
def TFIntegerCubic : Prop := tfZ*tfZ*tfZ = (100*256 : ℤ) • (tfZ*tfZ) - (900*256^2 : ℤ) • tfZ
noncomputable def tfB := tfON.toBasis.unitsSMul (fun p => Units.mk0 (tfS p) (tfS_ne p))
private lemma bapply (p : TFPos) : tfB p = tfS p • tfON p := by rw [tfB,Module.Basis.unitsSMul_apply]; rfl
private lemma scaledCol (q : TFPos) : (256:ℝ) • traceD (tfB q) = ∑ p, (tfZ p q : ℝ) • tfB p := by
  rw [←tfON.sum_repr ((256:ℝ) • traceD (tfB q))]; apply Finset.sum_congr rfl; intro p _
  rw [OrthonormalBasis.repr_apply_apply,real_inner_comm ((256:ℝ) • _),real_inner_smul_left,bapply,map_smul,real_inner_smul_left,bapply,smul_smul]
  apply congrArg (· • tfON p); have h := tfD_entry p q; change _ = (tfDZ p q : ℝ) * tfS p; linarith only [h]
private lemma tfBmatrix : LinearMap.toMatrixAlgEquiv tfB ((256:ℝ) • traceD) = (Int.castRingHom ℝ).mapMatrix tfZ := by
  apply Matrix.ext; intro p q; rw [LinearMap.toMatrixAlgEquiv_apply,LinearMap.smul_apply,scaledCol]; simp [map_sum,map_smul,Module.Basis.repr_self,Finset.sum_apply,Finsupp.single_apply]
lemma traceAxes_of_integer (h : TFIntegerCubic) : TraceAxisCubic := by
  let E := LinearMap.toMatrixAlgEquiv tfB
  let T : Module.End ℝ TraceTensor := (256:ℝ) • traceD
  have hz : E T = (Int.castRingHom ℝ).mapMatrix tfZ := tfBmatrix
  have e := congrArg (Int.castRingHom ℝ).mapMatrix h
  change (Int.castRingHom ℝ).mapMatrix (tfZ * tfZ * tfZ) = _ at e
  simp only [map_mul,map_sub,map_zsmul,←hz] at e
  have ht : T*T*T = (100*256:ℤ) • (T*T) - (900*256^2:ℤ) • T := by apply E.injective; simpa only [map_mul,map_sub,map_zsmul] using e
  intro i j
  have he := LinearMap.congr_fun ht (traceAxis i j)
  change (256:ℝ) • traceD ((256:ℝ) • traceD ((256:ℝ) • traceD _)) = (100*256:ℤ) • ((256:ℝ) • traceD ((256:ℝ) • traceD _)) - (900*256^2:ℤ) • ((256:ℝ) • traceD _) at he
  simp only [map_smul,←Int.cast_smul_eq_zsmul ℝ,smul_smul] at he
  apply smul_right_injective TraceTensor (show (256^3:ℝ) ≠ 0 by norm_num)
  dsimp only; rw [smul_sub,smul_smul,smul_smul]; convert he using 2 <;> norm_num
end E6InstantonComplex
