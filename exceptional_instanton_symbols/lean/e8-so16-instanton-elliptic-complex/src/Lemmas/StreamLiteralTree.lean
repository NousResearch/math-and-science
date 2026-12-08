import Lemmas.StreamL1
import Lemmas.StreamL2
import Lemmas.StreamL3
import Lemmas.StreamL4
import Lemmas.StreamR1
import Lemmas.StreamR2
import Lemmas.StreamR3
import Lemmas.StreamR4
import Lemmas.StreamR5
import Lemmas.StreamFixture
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
private lemma combine {α} (l : List α) (f : α → Bool) (a b : ℕ) (h : ((l.drop a).take b).all f) (ht : (l.drop (a+b)).all f) : (l.drop a).all f := by
  have hh := List.take_append_drop b (l.drop a); rw [← hh,List.all_append]; simp [h,List.drop_drop,ht]
theorem literal_tree : qRank false W = Module.finrank ℂ (space sequence) := by
  rw [← sequence_ok,priority_space,literal765,priority_space,← show access = original816 from funext access_ok]
  apply congrArg (fun S : Submodule ℂ (Fin 816 → ℂ) => Module.finrank ℂ S); apply cert_transpose
  · have hl : ((List.finRange 816).drop 0).all (leftCheck tree access) := by
      apply combine _ _ _ _ left0; apply combine _ _ _ _ left1; apply combine _ _ _ _ left2; apply combine _ _ _ _ left3; apply combine _ _ _ _ left4; decide +kernel
    exact fun i => List.all_eq_true.mp hl i (List.mem_finRange i)
  · have hr : (tree.items.drop 0).all (rightCheck tree access) := by
      apply combine _ _ _ _ right0; apply combine _ _ _ _ right1; apply combine _ _ _ _ right2; apply combine _ _ _ _ right3; apply combine _ _ _ _ right4; apply combine _ _ _ _ right5; decide +kernel
    exact List.all_eq_true.mp hr
end E8So16InstantonComplex.Stream
