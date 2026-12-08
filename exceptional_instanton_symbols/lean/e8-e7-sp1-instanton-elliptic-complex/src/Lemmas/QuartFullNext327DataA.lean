import Lemmas.QuartFullNextDualSort
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Next327A
open Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 11491669780810
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 11491669780810 = R := by unfold MP.rows R; rw [show MP.aids false 11491669780810 = qi by decide +kernel]
def raw : List Nat := eval% R.map encRow
def RR := raw.map (unRow 64)
lemma mat : R = RR := by apply beq_iff_eq.mp; decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Next327A
