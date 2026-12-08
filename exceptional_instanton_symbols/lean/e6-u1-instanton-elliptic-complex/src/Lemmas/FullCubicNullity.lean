import Lemmas.KahlerKernelProjection
import Lemmas.KahlerWedgeAbsorption
import Lemmas.ReducedCubicInjective
import Lemmas.KahlerTrace
namespace E6InstantonComplex
set_option maxRecDepth 8000 in
theorem fullCubicNullity : Module.finrank ℝ (cubicSynthesis e6u1Subspace).ker = 54 := by
  let l := (1/3 : ℝ) • centerTrace
  have hg : e6Subspace ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro w (⟨A,B,rfl⟩ | ⟨A,hA,rfl⟩)
    · change (1 / 3 : ℝ) * centerTrace (f4DerivForm A B) = 0
      rw [centerTrace_f4,mul_zero]
    · change (1 / 3 : ℝ) * centerTrace (iJordanForm A) = 0
      rw [centerTrace_iJordan,hA,mul_zero]
  have hw : l kahlerForm = 1 := by change (1 / 3 : ℝ) * centerTrace (iJordanForm albertOne) = 1; rw [centerTrace_iJordan]; norm_num [jtrace,albertOne]
  obtain ⟨e,_⟩ := kahlerKernelProjection e6Subspace kahlerForm l hg hw reducedCubicInjective kahlerWedgeAbsorption
  change Module.finrank ℝ (cubicSynthesis (e6Subspace ⊔ Submodule.span ℝ {kahlerForm})).ker = 54
  rw [e.finrank_eq]; simp
end E6InstantonComplex
