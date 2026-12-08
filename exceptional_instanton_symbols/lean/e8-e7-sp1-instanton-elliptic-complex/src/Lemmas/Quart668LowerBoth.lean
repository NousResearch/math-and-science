import Lemmas.QuartLargeLo621
import Lemmas.QuartSymFast
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Large
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private def ii := eval% selected false 13690693036362 769
private def qq := eval% matrix false 13690693036362 769 621
private def T := test false 13690693036362 ii qq 621 769
private theorem h : ∀ i : Fin 621, T i.val = true := by decide +kernel
theorem lower668 : 621 ≤ Module.finrank ℂ (space (quartBlock false 13690693036362)) ∧ 621 ≤ Module.finrank ℂ (space (quartBlock false 13757195891080)) := by
  refine ⟨conclude h,?_⟩
  have he := QuartSym.canon_rank false 13482317984144
  rw [← QuartSym.fast_eq,show QuartSym.canonFast false 13482317984144 = 13757195891080 by decide +kernel] at he
  change 621 ≤ QuartSym.blockRank false 13757195891080
  rw [he]; exact v621a_lower
end E8E7Sp1InstantonComplex.Replay.QuartNum.Large
