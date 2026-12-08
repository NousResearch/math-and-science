import Lemmas.SplitTwo
namespace E6Su6Sp1InstantonComplex
theorem deleted_two : Module.finrank ℂ (C2a.map (erase 0)) = 38 := by
  rw [C2a, Submodule.map_span, ← Set.range_comp]
  exact finrank_span_eq_card TwoRank.erasedLI
end E6Su6Sp1InstantonComplex
