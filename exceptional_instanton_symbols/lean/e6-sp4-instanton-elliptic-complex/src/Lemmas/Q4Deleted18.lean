import Lemmas.Q4Deleted18Near
namespace E6Sp4InstantonComplex.Q4Replay
open Lane Lane.B18
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def y := x.drop 32
private def j := y.drop 32
private def k := j.drop 16
private def l := k.drop 16
private theorem h4 : (x.take 32).all q = true := by decide +kernel
private theorem h5 : (y.take 32).all q = true := by decide +kernel
private theorem h6 : (j.take 16).all q = true := by decide +kernel
private theorem h7 : (k.take 16).all q = true := by decide +kernel
private theorem h8 : l.all q = true := by decide +kernel
private theorem hz : z.all q = true := front (middle (near (splitAll 32 h4 (splitAll 32 h5 (splitAll 16 h6 (splitAll 16 h7 h8))))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem deleted18 : deletedOK 18 := laneClose 18 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay
