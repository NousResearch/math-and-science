import Lemmas.Quart668CodesB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def T := ok 16777216 ca ma
lemma p0 : (C.take 10).all T = true := by decide +kernel
lemma p1 : ((C.drop 10).take 2).all T = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
