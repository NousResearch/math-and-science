import Lemmas.QuotientCongruence
namespace F4Sp3Sp1InstantonComplex
theorem split_transport (x : V) (hx : x ≠ 0) : ∃ z : Fin 28 → ℂ, z ≠ 0 ∧ Module.finrank ℝ (LinearMap.range (d1 x)) = cRank C2a z ∧ Module.finrank ℝ (LinearMap.range (d2 x)) = cRank C3a z ∧ Module.finrank ℝ (LinearMap.range (d3 x)) = cRank C4a z := by
  obtain ⟨z,hz,a,b,c⟩ := split_quotient_congruence x hx
  obtain ⟨d,e,f⟩ := real_quotient_ranks x
  exact ⟨z,hz,d.trans a,e.trans b,f.trans c⟩
end F4Sp3Sp1InstantonComplex
