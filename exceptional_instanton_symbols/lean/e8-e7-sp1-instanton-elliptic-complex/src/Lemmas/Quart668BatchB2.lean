import Lemmas.Quart668CodesB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma p2 : ((C.drop 12).take 5).all (ok 16777216 ca ma) = true := by decide +kernel
lemma p3 : ((C.drop 17).take 2).all (ok 16777216 ca ma) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
