import Lemmas.Q4Deleted20Front
namespace E6Sp4InstantonComplex.Q4Replay
open Lane Lane.B20
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def w := v.drop 64
private def x := w.drop 64
private def y := x.drop 32
private def yy := y.drop 16
private theorem h0 : (v.take 64).all q = true := by decide +kernel
private theorem h1 : (w.take 64).all q = true := by decide +kernel
private theorem h2 : (x.take 32).all q = true := by decide +kernel
private theorem h3 : (y.take 16).all q = true := by decide +kernel
private theorem h4 : yy.all q = true := by decide +kernel
private theorem hz : z.all q = true := front (splitAll 64 h0 (splitAll 64 h1 (splitAll 32 h2 (splitAll 16 h3 h4))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem deleted20 : deletedOK 20 := laneClose 20 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay
