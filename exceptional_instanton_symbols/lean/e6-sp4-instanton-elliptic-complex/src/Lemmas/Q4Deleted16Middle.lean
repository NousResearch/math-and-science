import Lemmas.Q4Deleted16Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def u := t.drop 128
def v := u.drop 128
private theorem hA : (t.take 128).all q = true := by decide +kernel
private theorem hB : (u.take 128).all q = true := by decide +kernel
theorem middle (h : v.all q = true) : t.all q = true := splitAll 128 hA (splitAll 128 hB h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
