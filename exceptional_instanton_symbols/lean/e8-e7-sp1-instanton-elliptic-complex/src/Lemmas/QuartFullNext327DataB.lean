import Lemmas.QuartFullNextFast
import Lemmas.QuartFullNextLower
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Next327B
open Chunks Dep
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 11558172635528
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 11558172635528 = R := by unfold MP.rows R; rw [show MP.aids false 11558172635528 = qi by decide +kernel]
def raw : List Nat := eval% R.reverse.map encRow
def RR := raw.map (unRow 64)
lemma mat : R.reverse = RR := by apply beq_iff_eq.mp; decide +kernel
def ds : List Nat := eval% (ker RR).map encRow
def C := ds.map (unRow 512)
lemma num : (keep C 340).length = 327 := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Next327B
