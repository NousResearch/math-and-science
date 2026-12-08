import Lemmas.Q4G5Upper46
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B46
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def w := v.drop 80
def a := v.drop 2
def b := a.drop 30
private theorem h0 : (v.take 1).all q = true := by decide +kernel
private theorem h1 : (a.take 30).all q = true := by decide +kernel
private theorem h2 : (b.take 20).all q = true := by decide +kernel
private theorem h3 : ((b.drop 20).take 28).all q = true := by decide +kernel
attribute [local irreducible] q
theorem nearEnd (hw : q (v[1]!) = true) (h : w.all q = true) : v.all q = true := by
  have hw' : ((v.drop 1).take 1).all q = true := by change (q (v[1]!) && true) = true; simpa using hw
  exact splitAll 1 h0 (splitAll 1 hw' (splitAll 30 h1 (splitAll 20 h2 (splitAll 28 h3 h))))
end E6Sp4InstantonComplex.Q4Replay.Lane.B46
