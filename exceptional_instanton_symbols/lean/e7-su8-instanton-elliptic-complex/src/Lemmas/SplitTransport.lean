import Lemmas.TrHodgeBase
namespace E7Su8InstantonComplex
theorem split_transport (x : V) (hx : x ≠ 0) : ∃ z : Fin 70 → ℂ, z ≠ 0 ∧ Module.finrank ℝ (d1 x).range = cRank C2a z ∧ Module.finrank ℝ (d2 x).range = cRank C3a z ∧ Module.finrank ℝ (d3 x).range = cRank C4a z := trTransportOfBase trHodgeBase x hx
end E7Su8InstantonComplex
