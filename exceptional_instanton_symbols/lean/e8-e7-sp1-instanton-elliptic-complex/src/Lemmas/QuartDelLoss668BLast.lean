import Lemmas.QuartDelLossUniversal
import Lemmas.Quart668RankB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private def ids : Nat := eval% Large.selected true 13619756937488 1021
private def q : Array Nat := eval% Large.matrix true 13619756937488 1021 614
private def T := Large.test true 13619756937488 ids q 614 1021
theorem high614c : valid true (13619756937488,614) := by
  upperGap 13619756937488 13757195891080 614 7 621 Cert668B.fullRank
  apply lowerAll (ids:=ids) (q:=q) (p:=1021)
  change (List.range 614).all T = true
  decide +kernel
private def ids2 : Nat := eval% Large.selected true 13619756941580 4093
private def q2 : Array Nat := eval% Large.matrix true 13619756941580 4093 586
private def T2 := Large.test true 13619756941580 ids2 q2 586 4093
theorem high586b : valid true (13619756941580,586) := by
  upperGap 13619756941580 13757195891080 586 35 621 Cert668B.fullRank
  apply lowerAll (ids:=ids2) (q:=q2) (p:=4093)
  change (List.range 586).all T2 = true
  decide +kernel
theorem last668b : valid true (13619756937488,614) ∧ valid true (13619756941580,586) := ⟨high614c,high586b⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
