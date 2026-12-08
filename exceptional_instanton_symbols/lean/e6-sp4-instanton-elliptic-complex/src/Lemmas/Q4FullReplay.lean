import Lemmas.Q4Buckets
import Lemmas.Q4FastRow
import Lemmas.Q4FullRankData
namespace E6Sp4InstantonComplex.Q4Replay
/-- Exact fraction-free elimination certificate for one full residue block. -/
def FullOK (b : Fin 64) : Prop := ThreeEC.rank? 1024 ((bucket b).map (fastRow false)) = some (fullRank b)
theorem fullOdd (b : Fin 64) (h : b.val % 2 ≠ 0) : FullOK b := by
  unfold FullOK; simp only [bucket,fullRank,ite_eq_right h,List.map_nil]; decide +kernel
end E6Sp4InstantonComplex.Q4Replay
