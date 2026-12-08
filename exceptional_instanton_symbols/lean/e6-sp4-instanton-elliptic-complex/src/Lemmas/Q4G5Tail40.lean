import Lemmas.Q4G5Next40
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B40
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem h0 : (j.take 6).all q = true := by decide +kernel
private theorem h1 : ((j.drop 7).take 6).all q = true := by decide +kernel
private theorem h2 : ((j.drop 13).take 27).all q = true := by decide +kernel
private theorem h3 : (j.drop 40).all q = true := by decide +kernel
attribute [local irreducible] q
theorem tail (a : q (v[94]!) = true) : j.all q = true := by
  have p : ((j.drop 6).take 1).all q = true := by change (q (v[94]!) && true) = true; simpa using a
  exact splitAll 6 h0 (splitAll 1 p (splitAll 6 h1 (splitAll 27 h2 h3)))
end E6Sp4InstantonComplex.Q4Replay.Lane.B40
