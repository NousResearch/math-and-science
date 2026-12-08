import Lemmas.QuartDelLoss620A
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private def ids : Nat := eval% Large.selected true 13548825033038 1021
private def q : Array Nat := eval% Large.matrix true 13548825033038 1021 614
private def T := Large.test true 13548825033038 ids q 614 1021
theorem high614a : valid true (13548825033038,614) := by
  upperGap 13548825033038 13690693036362 614 7 621 Cert668A.fullRank
  apply lowerAll (ids:=ids) (q:=q) (p:=1021)
  change (List.range 614).all T = true
  decide +kernel
private def ids2 : Nat := eval% Large.selected true 13548959250762 1021
private def q2 : Array Nat := eval% Large.matrix true 13548959250762 1021 586
private def T2 := Large.test true 13548959250762 ids2 q2 586 1021
theorem high586a : valid true (13548959250762,586) := by
  upperGap 13548959250762 13690693036362 586 35 621 Cert668A.fullRank
  apply lowerAll (ids:=ids2) (q:=q2) (p:=1021)
  change (List.range 586).all T2 = true
  decide +kernel
theorem base668a : valid true (13548820838862,620) ∧ valid true (13548825033038,614) ∧ valid true (13548959250762,586) := ⟨high620a,high614a,high586a⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
