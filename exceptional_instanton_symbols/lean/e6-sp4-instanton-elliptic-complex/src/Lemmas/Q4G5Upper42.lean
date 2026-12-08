import Lemmas.Q4G5Mid42
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B42
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def v := u.drop 80
private theorem h0 : (u.take 24).all q = true := by decide +kernel
private theorem h1 : ((u.drop 24).take 12).all q = true := by decide +kernel
private theorem h3 : ((u.drop 37).take 20).all q = true := by decide +kernel
private theorem h4 : ((u.drop 57).take 23).all q = true := by decide +kernel
attribute [local irreducible] q
theorem upper (a : q (u[36]!) = true) (h : v.all q = true) : u.all q = true := by
  have p : ((u.drop 36).take 1).all q = true := by change (q (u[36]!) && true) = true; simpa using a
  exact splitAll 24 h0 (splitAll 12 h1 (splitAll 1 p (splitAll 20 h3 (splitAll 23 h4 h))))
end E6Sp4InstantonComplex.Q4Replay.Lane.B42
