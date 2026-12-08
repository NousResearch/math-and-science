import Lemmas.TrBridge
import Lemmas.TrLiteral
namespace E7Spin12Sp1InstantonComplex
theorem split_dimensions : Module.finrank ℝ spin12Subspace = Module.finrank ℂ C2s ∧ Module.finrank ℝ spin12sp1Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3_spin12 = Module.finrank ℂ (csucc C2s) ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a := trDimsOfCheck trLiteral
end E7Spin12Sp1InstantonComplex
