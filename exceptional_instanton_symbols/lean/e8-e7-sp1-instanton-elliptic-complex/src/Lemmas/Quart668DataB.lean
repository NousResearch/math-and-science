import Lemmas.QuartFullNextFast
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
open Sparse Dep Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def w := 13757195891080
def I := eval% MP.aids false w
def R := I.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false w = R := by unfold MP.rows R; rw [show MP.aids false w = I by decide +kernel]
def raw := eval% R.map encRow
def RR := raw.map (unRow 64)
lemma mat : R = RR := by apply beq_iff_eq.mp; decide +kernel
def D := eval% (ker RR).map encRow
def C := D.map (unRow 668)
lemma n : (keep C 668).length = 621 := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
