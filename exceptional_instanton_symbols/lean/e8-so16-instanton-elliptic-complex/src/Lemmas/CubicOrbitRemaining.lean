import Lemmas.CubicOrbitChunks
namespace E8So16InstantonComplex
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
lemma c3_central_four : (blockMatrix 1 true (c3Cases 7).w).rank = 35 := by chunkPivotC 1 7
lemma c3_central_six : (blockMatrix 1 true (c3Cases 10).w).rank = 35 := by chunkPivotC 1 10
theorem c3_central_eight : (blockMatrix 1 true (c3Cases 12).w).rank = 35 := by chunkPivotC 1 12
end E8So16InstantonComplex
