import Lemmas.CubicOrbitTable
import Lemmas.CubicRepKernel
namespace E8So16InstantonComplex
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
private lemma v0 : (blockMatrix 1 true (c3Cases 0).w).rank = 0 := by apply cubic_rep_kernel _ _ []; decide +kernel
private lemma v2 : (blockMatrix 1 true (c3Cases 2).w).rank = 6 := by apply cubic_rep_kernel _ _ [16700,16954,17208,17462,18478,20256]; decide +kernel
private lemma v3 : (blockMatrix 1 true (c3Cases 3).w).rank = 1 := by apply cubic_rep_kernel _ _ [16669]; decide +kernel
private lemma v5 : (blockMatrix 1 true (c3Cases 5).w).rank = 7 := by apply cubic_rep_kernel _ _ [16830,16703,17211,17338,17846,18862,20259]; decide +kernel
private lemma v6 : (blockMatrix 1 true (c3Cases 6).w).rank = 1 := by apply cubic_rep_kernel _ _ [17310]; decide +kernel
private lemma v8 : (blockMatrix 1 true (c3Cases 8).w).rank = 7 := by apply cubic_rep_kernel _ _ [18366,18239,34495,67007,115775,20398,20271]; decide +kernel
private lemma v9 : (blockMatrix 1 true (c3Cases 9).w).rank = 1 := by apply cubic_rep_kernel _ _ [20255]; decide +kernel
private lemma v11 : (blockMatrix 1 true (c3Cases 11).w).rank = 7 := by apply cubic_rep_kernel _ _ [24383,40639,57022,73151,138175,268223,512063]; decide +kernel
lemma c3_base7 : (blockMatrix 1 false (c3Cases 13).w).rank = 7 := by apply cubic_rep_kernel _ _ [16707,16965,17481,18255,18513,20577,24447]; decide +kernel
lemma c3_base1 : (blockMatrix 1 false (c3Cases 20).w).rank = 1 := by apply cubic_rep_kernel _ _ [17350]; decide +kernel
theorem c3_small_deleted : ∀ j : Fin 13, (c3Cases (j.castLE (by decide))).full ≠ 35 → (blockMatrix 1 true (c3Cases (j.castLE (by decide))).w).rank = (c3Cases (j.castLE (by decide))).del := by
  intro j; fin_cases j; exacts [fun _ => v0,fun h => (h rfl).elim,fun _ => v2,fun _ => v3,fun h => (h rfl).elim,fun _ => v5,fun _ => v6,fun h => (h rfl).elim,fun _ => v8,fun _ => v9,fun h => (h rfl).elim,fun _ => v11,fun h => (h rfl).elim]
end E8So16InstantonComplex
