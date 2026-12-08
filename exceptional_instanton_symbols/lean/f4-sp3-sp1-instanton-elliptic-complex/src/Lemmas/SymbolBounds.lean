import Lemmas.RelativeQuartic
import Lemmas.SplitTransport
import Lemmas.SplitRankTwo
namespace F4Sp3Sp1InstantonComplex
theorem symbol_bounds (x : V) (hx : x ≠ 0) : 27 ≤ Module.finrank ℝ (LinearMap.range (d1 x)) ∧ 327 ≤ Module.finrank ℝ (LinearMap.range (d2 x)) ∧ 2305 ≤ Module.finrank ℝ (LinearMap.range (d3 x)) := by
  obtain ⟨z,hz,h1,h2,h3⟩ := split_transport x hx
  rw [h1,h2,h3]
  exact ⟨(split_rank_one z hz).ge, split_rank_two_lower z hz, lowest_weight C4a split_grading.1 split_grading.2.2.2 quartic_relative_rank z hz⟩
end F4Sp3Sp1InstantonComplex
