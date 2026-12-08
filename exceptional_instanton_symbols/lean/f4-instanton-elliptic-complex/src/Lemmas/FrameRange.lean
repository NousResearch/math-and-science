import Lemmas.FrameBilinear
import Lemmas.FramePairSum
namespace F4InstantonComplex
private theorem ord_mem (i j : Fin 26) (h : i<j) : derivForm (eVec i) (eVec j) ∈ LinearMap.range frame2 := by
  let p := pairCodeEquiv.symm ⟨(i,j),h⟩
  refine ⟨(-1/4:ℝ) • formUnit p, ?_⟩
  rw [map_smul,frame2_column,smul_smul]; norm_num; rfl
private theorem basis_mem (i j : Fin 26) : derivForm (eVec i) (eVec j) ∈ LinearMap.range frame2 := by
  rcases lt_trichotomy i j with l|e|g
  · exact ord_mem i j l
  · subst j; have dz : derivForm (eVec i) (eVec i) = 0 := by ext p; have t := congrArg (fun w : Form 2 => w p) (derForm_swap (eVec i) (eVec i)); simp only [PiLp.neg_apply] at t; change _ = (0:ℝ); linarith
    rw [dz]; exact Submodule.zero_mem _
  · rw [derForm_swap]; exact (LinearMap.range frame2).neg_mem (ord_mem j i g)
theorem frame2_range : LinearMap.range frame2 = f4Subspace := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩; simp only [frame2,LinearMap.coe_mk,AddHom.coe_mk]; apply Submodule.sum_mem; intro p _; apply Submodule.smul_mem; exact Submodule.subset_span ⟨_,_,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨X,Y,rfl⟩
    rw [derForm_expand]; apply Submodule.sum_mem; intro i _; apply Submodule.smul_mem
    rw [derForm_swap,derForm_expand]; apply Submodule.neg_mem; apply Submodule.sum_mem; intro j _; apply Submodule.smul_mem; exact basis_mem j i
end F4InstantonComplex
