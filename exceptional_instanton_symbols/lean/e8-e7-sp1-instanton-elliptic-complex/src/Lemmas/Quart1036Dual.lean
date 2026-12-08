import Lemmas.Quart1036Relations
import Lemmas.QuartFullNextDualSort
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem rankRel : Module.finrank ℂ (space S) = 63 := by
  rw [Dual.sort_dim]; apply @table_rank _ 128; decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
