import Lemmas.Quart668CodesA
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma p7 : ((C.drop 40).take 4).all (ok 16777216 ca ma) = true := by decide +kernel
lemma p8 : (C.drop 44).all (ok 16777216 ca ma) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
