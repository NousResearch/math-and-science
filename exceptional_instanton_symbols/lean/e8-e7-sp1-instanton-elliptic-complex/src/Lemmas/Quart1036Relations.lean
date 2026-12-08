import Lemmas.Quart1036Packed
import Lemmas.Quart1036StructGen
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def rawS : List Nat := eval% (syz qi).map Chunks.encRow
def S := rawS.map (Chunks.unRow 128)
def isNull (i : Nat) := (Dep.acc RR S[i]!).isEmpty
lemma lenS : S.length = 64 := by decide +kernel
lemma boundS : S.all (fun r => r.all (fun p => p.1 < 1036)) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
