import Lemmas.Q4DeletedG2Rank
namespace E6Sp4InstantonComplex.Q4Replay
open Lane.Fast
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def xs : List Q4Raw := eval% bucket 22
private def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
private theorem hxs : bucket 22 = xs := by decide +kernel
private theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
private theorem hr : rankFast 1024 rs = some (deletedRanks 22) := by decide +kernel
attribute [local irreducible] fastRow q4FastPackedRow bucket xs rs ThreeEC.rank? rankFast
theorem deleted22 : deletedOK 22 := by
  unfold deletedOK; rw [hxs,← funext (q4Fast_packed_eq true),hrs,← rank_eq]; exact hr
end E6Sp4InstantonComplex.Q4Replay
