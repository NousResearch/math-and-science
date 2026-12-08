import Lemmas.QuadChartIndex
namespace E8E7Sp1InstantonComplex.Replay.QuartNum
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def ids0 : List (G × Nat × Nat) := eval% qids false 11491669911878
def ids1 : List (G × Nat × Nat) := eval% qids true 11491669911878
private theorem h0 : qids false 11491669911878 = ids0 := by decide +kernel
private theorem h1 : qids true 11491669911878 = ids1 := by decide +kernel
def rdFrom (d : Bool) (l : List (G × Nat × Nat)) := l.map fun (g,a,b) => row4 d g a b
private theorem r0 : Sparse.rank? 200 (rdFrom false ids0) = some 100 := by decide +kernel
private theorem r1 : Sparse.rank? 200 (rdFrom true ids1) = some 66 := by decide +kernel
theorem model_sample : Module.finrank ℂ (Sparse.space (quartBlock false 11491669911878)) = 100 ∧ Module.finrank ℂ (Sparse.space (quartBlock true 11491669911878)) = 66 := by
  constructor
  · rw [blockEq false 11491669911878]; unfold block; rw [h0]; exact Sparse.table_rank r0
  · rw [blockEq true 11491669911878]; unfold block; rw [h1]; exact Sparse.table_rank r1
end E8E7Sp1InstantonComplex.Replay.QuartNum
