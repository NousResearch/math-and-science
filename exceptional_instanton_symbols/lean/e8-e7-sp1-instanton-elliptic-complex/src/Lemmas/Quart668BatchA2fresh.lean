import Lemmas.Quart668CodesA
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma p3 : ((C.drop 15).take 3).all (ok 16777216 ca ma) = true := by decide +kernel
lemma p4 : ((C.drop 18).take 3).all (ok 16777216 ca ma) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
