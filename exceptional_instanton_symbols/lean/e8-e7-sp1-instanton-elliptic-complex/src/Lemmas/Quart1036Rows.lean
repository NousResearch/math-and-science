import Lemmas.QuartFullNextFast
import Lemmas.QuartFullNextDual
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 11420733682060
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 11420733682060 = R := by unfold MP.rows R; rw [show MP.aids false 11420733682060 = qi by decide +kernel]
lemma rowlen : R.length = 1036 := by rw [R,List.length_map]; decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
