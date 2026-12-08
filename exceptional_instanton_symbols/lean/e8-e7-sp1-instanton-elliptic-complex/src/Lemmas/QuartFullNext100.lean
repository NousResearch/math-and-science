import Lemmas.QuartNumModel
import Lemmas.QuadChartMP
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Next100
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 11562467602696
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 11562467602696 = R := by unfold MP.rows R; rw [show MP.aids false 11562467602696 = qi by decide +kernel]
private theorem num : Sparse.rank? 160 R = some 100 := by decide +kernel
theorem fullRank : Module.finrank ℂ (Sparse.space (quartBlock false 11562467602696)) = 100 := MP.rank_of (src ▸ num)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Next100
