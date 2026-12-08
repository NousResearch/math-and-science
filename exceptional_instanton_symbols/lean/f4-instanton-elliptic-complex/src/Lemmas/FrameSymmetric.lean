import Lemmas.FrameData
import Lemmas.TraceAssociativity
namespace F4InstantonComplex
private noncomputable def tp (X Y : Albert) := jtrace (jmul X Y)
private theorem subtr (X Y Z : Albert) : tp (Albert.sub X Y) Z = tp X Z - tp Y Z := by simp [tp,jtrace,jmul,Albert.sub,odot,sub_mul,Finset.sum_sub_distrib]; ring
private theorem pair_swap (A B X Y : Albert) : tp (jderiv A B X) Y = tp (jderiv X Y A) B := by
  simp only [jderiv,subtr]; unfold tp; rw [trace_assoc A (jmul B X) Y,trace_assoc B (jmul A X) Y,trace_assoc X (jmul Y A) B,trace_assoc Y (jmul X A) B]; simp only [product_comm]
theorem frame2_entry_symm (p q : IncTuple 2) : frame2 (formUnit q) p = frame2 (formUnit p) q := by
  rw [frame2_column,frame2_column]; simp only [PiLp.smul_apply,smul_eq_mul]; unfold derivForm; change -4*(1/2*tp _ _) = -4*(1/2*tp _ _); rw [pair_swap]
noncomputable abbrev fbasis (k : ℕ) := EuclideanSpace.basisFun (IncTuple k) ℝ
theorem frameMat_entry {k} (L : Form k →ₗ[ℝ] Form k) (p q : IncTuple k) : LinearMap.toMatrix (fbasis k).toBasis (fbasis k).toBasis L p q = L (formUnit q) p := by
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  change (fbasis k).toBasis.equivFun (L (fbasis k q)) p = _
  rw [OrthonormalBasis.coe_toBasis_repr]; simp [fbasis,EuclideanSpace.basisFun_apply,formUnit,EuclideanSpace.single]
theorem frame2_selfadjoint : LinearMap.adjoint frame2 = frame2 := by
  apply (LinearMap.toMatrix (fbasis 2).toBasis (fbasis 2).toBasis).injective
  rw [LinearMap.toMatrix_adjoint]; ext p q; simp only [Matrix.conjTranspose_apply,star_trivial,frameMat_entry]; exact frame2_entry_symm q p
end F4InstantonComplex
