import Lemmas.Q4Deleted10Data
import Lemmas.Q4G1Chunks
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B10
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem s0 : ((v.drop 288).take 16).all q = true := by decide +kernel
private theorem s1 : ((v.drop 304).take 16).all q = true := by decide +kernel
attribute [local irreducible] v q
theorem m3a : (v.drop 320).all q = true → (v.drop 288).all q = true := fun h => G1Chunks.joinAt v q 288 16 s0 (G1Chunks.joinAt v q 304 16 s1 h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B10
