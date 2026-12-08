import Lemmas.SplitTwo
import Lemmas.FullThree
import Lemmas.FullFour
import Lemmas.DeletedTwo
import Lemmas.DeletedThree
import Lemmas.DeletedFour
import Lemmas.AxisSymmetry
import Lemmas.Grading
import Lemmas.LowestWeight
import Lemmas.Hyperplane
namespace E6Su6Sp1InstantonComplex
theorem split_bounds (z : Fin 40 → ℂ) (hz : z ≠ 0) : 39 ≤ cRank C2a z ∧ 703 ≤ cRank C3a z ∧ 7697 ≤ cRank C4a z := by
  obtain ⟨hi,h2,h3,h4⟩ := split_grading
  refine ⟨lowest_weight C2a hi h2 ?_ z hz,lowest_weight C3a hi h3 ?_ z hz,lowest_weight C4a hi h4 ?_ z hz⟩
  · intro i; have h := hyperplane_rank C2a i; rw [split_two.2,(axis_symmetry i).1,deleted_two] at h; norm_num [Nat.choose] at h; omega
  · intro i; have h := hyperplane_rank C3a i; rw [full_three,(axis_symmetry i).2.1,deleted_three] at h; norm_num [Nat.choose] at h; omega
  · intro i; have h := hyperplane_rank C4a i; rw [full_four,(axis_symmetry i).2.2,deleted_four] at h; norm_num [Nat.choose] at h; omega
end E6Su6Sp1InstantonComplex
