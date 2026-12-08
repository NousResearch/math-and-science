import Lemmas.TrBridge
import Lemmas.TrLiteral
namespace E7Spin12Sp1InstantonComplex
theorem split_transport (x : V) (hx : x ≠ 0) : ∃ z : Fin 64 → ℂ, z ≠ 0 ∧ Module.finrank ℝ (d1 x).range = cRank C2a z ∧ Module.finrank ℝ (d2 x).range = cRank C3a z ∧ Module.finrank ℝ (d3 x).range = cRank C4a z := trTransportOfCheck trLiteral x hx
end E7Spin12Sp1InstantonComplex
