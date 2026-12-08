import Lemmas.QuartDelLossUniversal
import Lemmas.Quart1036Rank
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private def ids : Nat := eval% Large.selected true 15818780193164 1021
private def q : Array Nat := eval% Large.matrix true 15818780193164 1021 972
private def T := Large.test true 15818780193164 ids q 972 1021
theorem high972 : valid true (15818780193164,972) := by
  upperGap 15818780193164 11420733682060 972 1 973 Q1036.fullRank
  apply lowerAll (ids:=ids) (q:=q) (p:=1021)
  change (List.range 972).all T = true
  decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
