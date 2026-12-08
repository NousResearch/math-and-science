import Lemmas.QuartSymCanon
import Lemmas.QuarticGlobalBridge
namespace E8E7Sp1InstantonComplex.QuartSym
open QuarticDictionary
set_option maxHeartbeats 500000
def orbitKeys (d : Bool) : List ℕ := keys4.map (canonKey d)
theorem ideal4_canonical (d : Bool) : idealDim false 4 d = ((orbitKeys d).map (blockRank d)).sum := by
  rw [ideal4_block_sum]; unfold orbitKeys; rw [List.map_map]; apply congrArg List.sum
  apply List.map_congr_left; exact fun w _ => (canon_rank d w).symm
theorem ideal4_weighted (d : Bool) : idealDim false 4 d = ∑ n ∈ (orbitKeys d).toFinset, (orbitKeys d).count n * blockRank d n := by
  rw [ideal4_canonical,Finset.sum_list_map_count]; simp
end E8E7Sp1InstantonComplex.QuartSym
