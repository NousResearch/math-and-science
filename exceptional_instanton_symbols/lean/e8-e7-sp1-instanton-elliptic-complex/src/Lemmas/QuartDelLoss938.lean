import Lemmas.QuartDelLossUniversal
import Lemmas.Quart1036Rank
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private def ids : Nat := eval% Large.selected true 11420733682060 1021
private def q : Array Nat := eval% Large.matrix true 11420733682060 1021 938
private def T := Large.test true 11420733682060 ids q 938 1021
theorem high938 : valid true (11420733682060,938) := by
  upperGap 11420733682060 11420733682060 938 35 973 Q1036.fullRank
  apply lowerAll (ids:=ids) (q:=q) (p:=1021)
  change (List.range 938).all T = true
  decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
