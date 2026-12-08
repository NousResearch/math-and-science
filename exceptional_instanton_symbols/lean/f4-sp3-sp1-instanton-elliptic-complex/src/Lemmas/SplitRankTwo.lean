import Lemmas.RestrictedThree
import Lemmas.SplitRankOne
namespace F4Sp3Sp1InstantonComplex
theorem split_rank_two_lower (z : Fin 28 → ℂ) (hz : z ≠ 0) : 327 ≤ cRank C3a z := by
  apply lowest_weight C3a split_grading.1 split_grading.2.2.1 _ z hz
  intro i; have h := hyperplane_rank C3a i; rw [split_all_three,restricted_three] at h; norm_num [Nat.choose] at h; omega
end F4Sp3Sp1InstantonComplex
