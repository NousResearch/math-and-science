import Lemmas.Q4DeletedLane32C
namespace E6Sp4InstantonComplex.Q4Replay
open Lane Lane.B32
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def yyy := (yy.drop 96).drop 96
private theorem h6 : (yyy.take 32).all q = true := by decide +kernel
private theorem h7 : ((yyy.drop 32).take 32).all q = true := by decide +kernel
private theorem h8 : (((yyy.drop 32).drop 32).take 32).all q = true := by decide +kernel
private theorem h9 : (((yyy.drop 32).drop 32).drop 32).all q = true := by decide +kernel
private theorem htail : yyy.all q = true := splitAll 32 h6 (splitAll 32 h7 (splitAll 32 h8 h9))
private theorem htt : yy.all q = true := splitAll 96 h4 (splitAll 96 h5 htail)
private theorem ht : y.all q = true := splitAll 128 h2 (splitAll 128 h3 htt)
private theorem hc : z.all q = true := splitAll 256 h0 (splitAll 256 h1 ht)
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk
theorem deleted32 : deletedOK 32 := laneClose 32 xs rs d hxs hrs hc hn
end E6Sp4InstantonComplex.Q4Replay
