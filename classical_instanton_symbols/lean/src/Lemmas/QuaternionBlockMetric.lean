import Lemmas.CIIActionImage
namespace CartanClassicalInstantonSymbols
open scoped Quaternion
noncomputable def ciiBlock (z : ℍ) : Matrix (Fin 2) (Fin 2) ℂ := !![⟨z.re,z.imI⟩, ⟨z.imJ,z.imK⟩; ⟨-z.imJ,z.imK⟩, ⟨z.re,-z.imI⟩]
noncomputable def ciiJ : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
theorem cii_block_calculus (z w : ℍ) : ciiBlock (z*w) = ciiBlock z * ciiBlock w ∧ ciiBlock (star z) = -ciiJ * (ciiBlock z).transpose * ciiJ ∧ (ciiBlock z).det = ((Quaternion.normSq z : ℝ) : ℂ) := by
  refine ⟨?_,?_,?_⟩
  · apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [ciiBlock,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring
  · apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [ciiBlock,ciiJ,Matrix.mul_apply,Matrix.vecMul, dotProduct,Matrix.transpose_apply,Fin.sum_univ_two]
  · apply Complex.ext <;> simp [ciiBlock,Matrix.det_fin_two,Quaternion.normSq_def,Complex.mul_re,Complex.mul_im] <;> ring
end CartanClassicalInstantonSymbols
