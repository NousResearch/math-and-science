import Lemmas.StreamStage3872
namespace E8So16InstantonComplex.D764
open Sparse E8So16InstantonComplex.Stream
open private b0 from Lemmas.StreamStage3872 in
def pre3776 := b0
open private b0 from Lemmas.StreamStage3872 in
lemma final_step (h : space (sequence.take 3776) = space pre3776) : qRank false E8So16InstantonComplex.Stream.W = 765 := by
  have he := block b0 basis3872 sequence 3776 96 part3872 (by set_option maxRecDepth 30000 in decide +kernel) h
  change space (sequence.take 3872) = space basis3872 at he
  rw [take_all] at he; rw [literal_tree,he]; exact final_basis_rank
end E8So16InstantonComplex.D764
