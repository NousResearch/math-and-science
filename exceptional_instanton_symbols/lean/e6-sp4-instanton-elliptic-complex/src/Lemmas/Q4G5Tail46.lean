import Lemmas.Q4G5Near46
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B46
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem h0 : (w.take 5).all q = true := by decide +kernel
private theorem h1 : ((w.drop 6).take 3).all q = true := by decide +kernel
private theorem h2 : (w.drop 10).all q = true := by decide +kernel
attribute [local irreducible] q
theorem tail (a : q (v[85]!) = true) (b : q (v[89]!) = true) : w.all q = true := by
  have p : ((w.drop 5).take 1).all q = true := by change (q (v[85]!) && true) = true; simpa using a
  have r : ((w.drop 9).take 1).all q = true := by change (q (v[89]!) && true) = true; simpa using b
  exact splitAll 5 h0 (splitAll 1 p (splitAll 3 h1 (splitAll 1 r h2)))
end E6Sp4InstantonComplex.Q4Replay.Lane.B46
