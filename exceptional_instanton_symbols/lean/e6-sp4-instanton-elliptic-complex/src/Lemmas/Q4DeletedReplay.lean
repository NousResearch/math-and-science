import Lemmas.Q4Buckets
import Lemmas.Q4FastRow
import Lemmas.Q4DeletedPayload
namespace E6Sp4InstantonComplex.Q4Replay
/-- The concrete elimination test for one clipped quartic block. -/
def deletedOK (b : Fin 64) : Prop := ThreeEC.rank? 1024 ((bucket b).map (fastRow true)) = some (deletedRanks b)
theorem deletedOdd (b : Fin 64) (h : b.val % 2 ≠ 0) : deletedOK b := by
  unfold deletedOK; simp only [bucket,deletedRanks,ite_eq_right h,List.map_nil]; decide +kernel
end E6Sp4InstantonComplex.Q4Replay
