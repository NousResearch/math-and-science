import Lemmas.SplitRankTables
import Lemmas.SplitRankReplay
namespace F4Sp3Sp1InstantonComplex.C3Sparse
open ZRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
private lemma ff' (i : U) : ∀ g : Fin 24, onestep rows wrow dcoef fcomb (i,g) = true := by fin_cases i <;> decide +kernel
theorem forward_combo : Combinations (fun p => val (rows p)) (fun i => val (wrow i)) := replay (fun p => ff' p.1 p.2)
end F4Sp3Sp1InstantonComplex.C3Sparse
