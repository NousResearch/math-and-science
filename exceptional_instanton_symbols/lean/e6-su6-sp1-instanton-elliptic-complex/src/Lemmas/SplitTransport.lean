import Lemmas.TransportBridge
import Lemmas.TransportCert
namespace E6Su6Sp1InstantonComplex
theorem split_transport (x : V) (hx : x ≠ 0) : ∃ z : Fin 40 → ℂ, z ≠ 0 ∧ Module.finrank ℝ (LinearMap.range (d1 x)) = cRank C2a z ∧ Module.finrank ℝ (LinearMap.range (d2 x)) = cRank C3a z ∧ Module.finrank ℝ (LinearMap.range (d3 x)) = cRank C4a z := by
  refine ⟨cpull1 splitE (scalarCast x), (cpull1 splitE).map_ne_zero_iff.mpr (scalarCast_ne_zero hx), ?_⟩
  obtain ⟨h1,h2,h3⟩ := real_quotient_ranks x
  refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_⟩
  · simpa only [trBaseFull trAllOK] using trRank su6sp1Subspace x
  · simpa only [trW3 trAllOK] using trRank W3 x
  · simpa only [trW4 trAllOK] using trRank W4 x
end E6Su6Sp1InstantonComplex
