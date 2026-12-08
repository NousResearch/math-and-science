import Lemmas.QuartDelLossUniversal
import Lemmas.Quart668RankB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private def ids : Nat := eval% Large.selected true 13482317984144 1021
private def q : Array Nat := eval% Large.matrix true 13482317984144 1021 620
private def T := Large.test true 13482317984144 ids q 620 1021
theorem high620b : valid true (13482317984144,620) := by
  upperGap 13482317984144 13757195891080 620 1 621 Cert668B.fullRank
  apply lowerAll (ids:=ids) (q:=q) (p:=1021)
  change (List.range 620).all T = true
  decide +kernel
private def ids2 : Nat := eval% Large.selected true 13482317988236 1021
private def q2 : Array Nat := eval% Large.matrix true 13482317988236 1021 614
private def T2 := Large.test true 13482317988236 ids2 q2 614 1021
theorem high614b : valid true (13482317988236,614) := by
  upperGap 13482317988236 13757195891080 614 7 621 Cert668B.fullRank
  apply lowerAll (ids:=ids2) (q:=q2) (p:=1021)
  change (List.range 614).all T2 = true
  decide +kernel
theorem first668b : valid true (13482317984144,620) ∧ valid true (13482317988236,614) := ⟨high620b,high614b⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
