import Lemmas.Q4DeletedLane14FastEnd
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B14
open G1Chunks
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false
attribute [local irreducible] y q z d rs xs
private theorem hmid : y.all q = true := by
  have p := joinAt y q 96 32 part32_3 (tC (tD1 lastFast))
  have u := joinAt y q 64 32 part32_2 p
  have v := joinAt y q 32 32 part32_1 u
  exact joinAt y q 0 32 part32_0 v
private theorem hc : z.all q = true := by
  have hm := hmid
  unfold y at hm
  exact splitAll (xs := z) (f := q) 256 h0 (splitAll (xs := z.drop 256) (f := q) 256 h1 hm)
theorem _root_.E6Sp4InstantonComplex.Q4Replay.deleted14 : deletedOK 14 := by
  have h := hc
  unfold z q at h
  exact laneClose 14 xs rs d hxs hrs h hn
end E6Sp4InstantonComplex.Q4Replay.Lane.B14
