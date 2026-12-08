import Lemmas.TrBaseCheck
namespace E6Sp4InstantonComplex
theorem trTransportOfCheck (hc : ∀ g i j, trCheck g i j = true) : (Module.finrank ℝ sp4Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a) ∧ ∀ x : V, x ≠ 0 → ∃ z : CV, z ≠ 0 ∧ Module.finrank ℝ (d1 x).range = cRank C2a z ∧ Module.finrank ℝ (d2 x).range = cRank C3a z ∧ Module.finrank ℝ (d3 x).range = cRank C4a z := trTransportOfBase trE (trBaseOfCheck hc)
end E6Sp4InstantonComplex
