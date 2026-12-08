import Mathlib

namespace E6InstantonComplex

theorem squareKernel {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : ι → Module.End ℝ E) :
    let D := ∑ a, (T a).adjoint.comp (T a)
    D.adjoint = D ∧ D.ker = ⨅ a, (T a).ker := by
  classical
  dsimp only
  constructor
  · simp only [map_sum, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  · ext x
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro hx a
      have hs : ∑ i, inner ℝ (T i x) (T i x) = 0 := by
        simpa only [LinearMap.sum_apply, sum_inner, LinearMap.comp_apply,
          LinearMap.adjoint_inner_left, inner_zero_left] using congrArg (fun y : E => inner ℝ y x) hx
      exact inner_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => real_inner_self_nonneg (x := T i x))).mp hs a (Finset.mem_univ _))
    · intro hx
      simp [LinearMap.sum_apply, LinearMap.comp_apply, hx]

end E6InstantonComplex
