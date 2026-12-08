import Lemmas.QuartLargeData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Large
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private def ii := eval% selected false 13482317984144 769
private def qq := eval% matrix false 13482317984144 769 621
private def T := test false 13482317984144 ii qq 621 769
private theorem h : ∀ i : Fin 621, T i.val = true := by decide +kernel
theorem v621a_lower : 621 ≤ Module.finrank ℂ (space (quartBlock false 13482317984144)) := conclude h
end E8E7Sp1InstantonComplex.Replay.QuartNum.Large
