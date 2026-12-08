import Lemmas.FiniteDerivRank
namespace E6InstantonComplex
theorem derivBlockRank : Module.finrank ℝ derivBlock = 52 := by rw [deriv_finite_span, finiteDerivRank]
end E6InstantonComplex
