import Lemmas.StreamStageSpan3536
import Lemmas.StreamStage3664
import Lemmas.StreamStage3776
import Lemmas.StreamStage3872
namespace E8So16InstantonComplex.Stream
open Sparse
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
theorem final_span : space sequence = space basis3872 := by
  have s1 := block _ _ sequence 3536 128 part3664 (by decide +kernel) span3536
  have s2 := block _ _ sequence 3664 112 part3776 (by decide +kernel) s1
  have s3 := block _ _ sequence 3776 96 part3872 (by decide +kernel) s2
  rw [←take_all]
  exact s3
theorem full765 : qRank false W = 765 := by
  rw [literal_tree,final_span,final_basis_rank]
end E8So16InstantonComplex.Stream
