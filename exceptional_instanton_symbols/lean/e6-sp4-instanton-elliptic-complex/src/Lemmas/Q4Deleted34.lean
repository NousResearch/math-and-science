import Lemmas.Q4DeletedLane34B
namespace E6Sp4InstantonComplex.Q4Replay
open Lane Lane.B34
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def t1 := g.drop 16
private def t2 := t1.drop 16
private def t3 := t2.drop 16
private def t4 := t3.drop 16
private def t5 := t4.drop 16
private def t6 := t5.drop 16
private theorem k0 : (g.take 16).all q = true := by decide +kernel
private theorem k1 : (t1.take 16).all q = true := by decide +kernel
private theorem k2 : (t2.take 16).all q = true := by decide +kernel
private theorem k3 : (t3.take 16).all q = true := by decide +kernel
private theorem k4 : (t4.take 16).all q = true := by decide +kernel
private theorem k5 : (t5.take 16).all q = true := by decide +kernel
private theorem k6 : t6.all q = true := by decide +kernel
private theorem hg : g.all q = true := splitAll 16 k0 (splitAll 16 k1 (splitAll 16 k2 (splitAll 16 k3 (splitAll 16 k4 (splitAll 16 k5 k6)))))
private theorem hc : z.all q = true := splitAll 256 h0 (splitAll 256 h1 (splitAll 128 h2 (splitAll 128 h3 (splitAll 96 h4 (splitAll 32 h5 hg)))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk
theorem deleted34 : deletedOK 34 := laneClose 34 xs rs d hxs hrs hc hn
end E6Sp4InstantonComplex.Q4Replay
