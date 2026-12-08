import Lemmas.QuartZeroFullIdPack
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def II := (List.range 2016).map id
def RR := II.map idRow
theorem sameRows : R = RR := by
  have h : ids.toList = II := by decide +kernel
  rw [R,RR,h]
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
