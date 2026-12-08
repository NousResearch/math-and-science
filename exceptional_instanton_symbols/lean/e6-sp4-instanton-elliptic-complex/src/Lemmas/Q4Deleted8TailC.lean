import Lemmas.Q4Deleted8Front
import Lemmas.Q4G1Chunks
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B8
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
g1_block v q 624 1 24 t4
g1_block v q 648 1 18 t5
private theorem fin : (v.drop 666).all q = true := by decide +kernel
theorem tailDone : (v.drop 624).all q = true := t4 (t5 fin)
end E6Sp4InstantonComplex.Q4Replay.Lane.B8
