import Lemmas.Quart668CodesB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma p5 : ((C.drop 21).take 2).all (ok 16777216 ca ma) = true := by decide +kernel
lemma p6 : ((C.drop 23).take 2).all (ok 16777216 ca ma) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
