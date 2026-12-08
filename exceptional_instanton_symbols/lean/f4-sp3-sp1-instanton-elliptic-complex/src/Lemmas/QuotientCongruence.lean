import Lemmas.PullSpaces
namespace F4Sp3Sp1InstantonComplex
theorem split_quotient_congruence (x : V) (hx : x ≠ 0) : ∃ z : Fin 28 → ℂ, z ≠ 0 ∧ rRank sp3sp1Subspace x = cRank C2a z ∧ rRank W3 x = cRank C3a z ∧ rRank W4 x = cRank C4a z := by
  let y := scalarCast x
  refine ⟨cpull1 splitE y,fun h => scalarCast_ne_zero hx ((cpull1 splitE).map_eq_zero_iff.mp h),?_,?_,?_⟩
  · rw [(literal_quotient_ranks x).1,←pull_spaces.2]; exact cpull_rank splitE _ y
  · rw [(literal_quotient_ranks x).2.1,C3a,←pull_spaces.2,←cpull_succ]; exact cpull_rank splitE _ y
  · rw [(literal_quotient_ranks x).2.2,C4a,C3a,←pull_spaces.2,←cpull_succ,←cpull_succ]; exact cpull_rank splitE _ y
end F4Sp3Sp1InstantonComplex
