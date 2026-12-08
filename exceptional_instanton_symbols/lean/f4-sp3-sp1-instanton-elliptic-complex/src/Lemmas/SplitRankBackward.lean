import Lemmas.SplitRankTables
import Lemmas.SplitRankReplay
namespace F4Sp3Sp1InstantonComplex.C3Sparse
open ZRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
private lemma gg' (b : Fin 23) : ∀ j : Fin 28, onestep wrow rows ecoef gcomb (Fin.ofNat 644 (28*b.val+j.val)) = true := by fin_cases b <;> decide +kernel
theorem backward_combo : Combinations (fun i => val (wrow i)) (fun p => val (rows p)) := by
 apply replay (d:=ecoef) (f:=gcomb); intro i
 let b : Fin 23 := ⟨i.val/28,by omega⟩
 let j : Fin 28 := Fin.ofNat 28 i.val
 have he : Fin.ofNat 644 (28*b.val+j.val) = i := by apply Fin.ext; change (28*(i.val/28)+i.val%28)%644=i.val; omega
 simpa only [he] using gg' b j
end F4Sp3Sp1InstantonComplex.C3Sparse
