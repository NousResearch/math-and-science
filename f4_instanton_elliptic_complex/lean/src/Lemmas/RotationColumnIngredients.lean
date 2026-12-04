import Lemmas.RotationRawRecovery
import Lemmas.RotationChangeBasis
namespace F4InstantonComplex.RotCert
open FrameCert
theorem raw_slot (i : Fin 26) (hi : 2 ≤ i.val) : ac (raw (i.val+1)) = (0,eVec i) := by
  have h := cert_s_eq (.inr i)
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simpa [certRow,h0,h1,certS,scale,ev,certBasis,Module.Basis.prod_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,eVec] using h
private lemma diagLift (s t : ℝ) : ((0:ℝ),diagV s t) = s • ((0:ℝ),eVec (0:Fin 26)) + t • ((Real.sqrt 3) • ((0:ℝ),eVec (1:Fin 26))) := by ext <;> simp [diagV,smul_smul,mul_comm]
theorem raw_diff (i : Fin 26) : (0,diffV i) = ac (raw (cyc (sl (i.val+1)))) - ac (raw (cyc (cyc (sl (i.val+1))))) := by
  have h0 := cert_s_eq (.inr (0:Fin 26)); have h1 := cert_s_eq (.inr (1:Fin 26))
  simp [certRow,certS,scale,ev,certBasis,Module.Basis.prod_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] at h0 h1
  have v0 : (0,eVec (0:Fin 26)) = ac (raw 0) - ac (raw 1) := by simpa [eVec,sub_eq_add_neg] using h0.symm
  have v1 : (Real.sqrt 3) • (0,eVec (1:Fin 26)) = ac (raw 0) + ac (raw 1) - (2:ℝ) • ac (raw 2) := by simpa [eVec,sub_eq_add_neg,add_assoc] using h1.symm
  unfold diffV; split_ifs with h h'
  · have hh : cyc (sl (i.val+1)) = 1 := by dsimp [sl,cyc]; omega
    rw [hh,diagLift,v0,v1]; change _ = ac (raw 1) - ac (raw 2); module
  · have hh : cyc (sl (i.val+1)) = 2 := by dsimp [sl,cyc]; omega
    rw [hh,diagLift,v0,v1]; change _ = ac (raw 2) - ac (raw 0); module
  · have hh : cyc (sl (i.val+1)) = 0 := by dsimp [sl,cyc]; omega
    rw [hh]; change _ = ac (raw 0) - ac (raw 1); simpa [diagV] using v0
end F4InstantonComplex.RotCert
