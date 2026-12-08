import Lemmas.DerivReconstruct
import Lemmas.PivotReconstruction
namespace E6InstantonComplex
theorem finiteDerivRank : Module.finrank ℝ finiteDerivBlock = 52 := by
  have hn (i : Fin 52) : derivDiag i ≠ 0 := by unfold derivDiag; split_ifs <;> norm_num
  exact rankOfPivotReconstruction derivGen derivPick derivPivot derivDiag hn derivMinor derivReconstruct
end E6InstantonComplex
