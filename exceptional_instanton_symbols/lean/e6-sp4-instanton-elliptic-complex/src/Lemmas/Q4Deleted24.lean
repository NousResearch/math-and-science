import Lemmas.Q4DeletedLane
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def xs : List Q4Raw := eval% bucket 24
private def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
private theorem hxs : bucket 24 = xs := by decide +kernel
private theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
private theorem hr : ThreeEC.rank? 1024 rs = some (deletedRanks 24) := by decide +kernel
attribute [local irreducible] fastRow q4FastPackedRow bucket xs rs ThreeEC.rank?
theorem deleted24 : deletedOK 24 := by
  unfold deletedOK; rw [hxs,← funext (q4Fast_packed_eq true),hrs]; exact hr
end E6Sp4InstantonComplex.Q4Replay
