import Lemmas.F4Projector
namespace F4InstantonComplex
private theorem mat_rc {k l} (L : Form k →ₗ[ℝ] Form l) (p : IncTuple l) (q : IncTuple k) : LinearMap.toMatrix (fbasis k).toBasis (fbasis l).toBasis L p q = L (formUnit q) p := by
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  change (fbasis l).toBasis.equivFun (L (fbasis k q)) p = _
  rw [OrthonormalBasis.coe_toBasis_repr]; simp [fbasis,EuclideanSpace.basisFun_apply,formUnit,EuclideanSpace.single]
theorem adjoint_rc {k l} (L : Form k →ₗ[ℝ] Form l) (p : IncTuple l) (q : IncTuple k) : LinearMap.adjoint L (formUnit p) q = L (formUnit q) p := by
  rw [← mat_rc,LinearMap.toMatrix_adjoint,Matrix.conjTranspose_apply,star_trivial,mat_rc]
def cut {k} (p : IncTuple (k+1)) (a : Fin (k+1)) : IncTuple k := ⟨p.val ∘ a.succAbove,p.property.comp (Fin.strictMono_succAbove a)⟩
private theorem ev (j i : Fin 26) : eVec i j = if j=i then 1 else 0 := by change (Pi.single i 1 : Fin 26 → ℝ) j = _; exact Pi.single_apply ..
theorem wedge_rc {k} (i : Fin 26) (w : Form k) (p : IncTuple (k+1)) : wedge1 (eVec i) w p = ∑ a : Fin (k+1), if p.val a=i then (-1:ℝ)^a.val * w (cut p a) else 0 := by
  change (∑ a : Fin (k+1), (-1:ℝ)^a.val * eVec i (p.val a)* w (cut p a)) = _
  apply Finset.sum_congr rfl; intro a _; rw [ev]; split <;> ring
theorem adjoint_wedge_column {k} (i : Fin 26) (p : IncTuple (k+1)) : LinearMap.adjoint (wedge1 (k:=k) (eVec i)) (formUnit p) = ∑ a : Fin (k+1), (if p.val a=i then (-1:ℝ)^a.val else 0) • formUnit (cut p a) := by
  ext q; rw [adjoint_rc,wedge_rc]
  change _ = (PiLp.proj 2 (fun _ : IncTuple k => ℝ) q : Form k →L[ℝ] ℝ) _
  rw [map_sum]; apply Finset.sum_congr rfl; intro a _; change _ = _ * formUnit _ q
  simp only [formUnit_apply]; split_ifs <;> simp_all
end F4InstantonComplex
