import Lemmas.Quart668CodesA
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def T := ok 16777216 ca ma
lemma p0 : (C.take 5).all T = true := by decide +kernel
lemma p1 : ((C.drop 5).take 5).all T = true := by decide +kernel
lemma p2 : ((C.drop 10).take 5).all T = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
