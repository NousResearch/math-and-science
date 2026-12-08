import Lemmas.Q4Deleted30Middle
namespace E6Sp4InstantonComplex.Q4Replay
open Lane G3Thirty
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def t1 := b4.drop 64
private def t2 := t1.drop 64
private def t3 := t2.drop 32
private def t4 := t3.drop 32
private def t5 := t4.drop 16
private def t6 := t5.drop 16
private def t7 := t6.drop 16
private theorem k0 : (b4.take 64).all qf = true := by decide +kernel
private theorem k1 : (t1.take 64).all qf = true := by decide +kernel
private theorem k2 : (t2.take 32).all qf = true := by decide +kernel
private theorem k3 : (t3.take 32).all qf = true := by decide +kernel
private theorem k4 : (t4.take 16).all qf = true := by decide +kernel
private theorem k5 : (t5.take 16).all qf = true := by decide +kernel
private theorem k6 : (t6.take 16).all qf = true := by decide +kernel
private theorem k7 : t7.all qf = true := by decide +kernel
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
private theorem tailOK : b4.all qf = true := splitAll 64 k0 (splitAll 64 k1 (splitAll 32 k2 (splitAll 32 k3 (splitAll 16 k4 (splitAll 16 k5 (splitAll 16 k6 k7))))))
private theorem hb : b.all q = true := by
  change b.all (chk d) = true
  rw [← Fast.check_eq]; exact middle tailOK
private theorem hc : z.all q = true := splitAll 256 h0 (splitAll 256 h1 hb)
theorem deleted30 : deletedOK 30 := laneClose 30 xs rs d hxs hrs hc hn
end E6Sp4InstantonComplex.Q4Replay
