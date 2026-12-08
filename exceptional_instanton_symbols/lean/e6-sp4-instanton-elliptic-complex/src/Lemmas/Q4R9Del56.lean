import Lemmas.Q4R9Del56Source
namespace E6Sp4InstantonComplex.Q4Replay
open Lane.B56
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem h56rank : Lane.Fast.rankFast 1024 rs = some (deletedRanks 56) := by decide +kernel
attribute [local irreducible] fastRow q4FastPackedRow bucket xs rs ThreeEC.rank? Lane.Fast.rankFast
theorem r9del56 : deletedOK 56 := by
  unfold deletedOK
  rw [hxs, ← funext (q4Fast_packed_eq true), hrs, ← Lane.Fast.rank_eq]
  exact h56rank
end E6Sp4InstantonComplex.Q4Replay
