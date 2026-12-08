import Lemmas.StreamStage3776
import Lemmas.D764ChainE
import Lemmas.D764ChainFinal
import Lemmas.D764Loss
namespace E8So16InstantonComplex
open Sparse E8So16InstantonComplex.Stream
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
open private b0 b1 from Lemmas.StreamStage3776 in
theorem deleted_big764 : qRank true (deletedDecode8 7152786) = 764 := by
  have p : space (sequence.take 3776) = space b1 := block b0 b1 sequence 3664 112 part3776 (by decide +kernel) D764.p3664
  apply Nat.succ.inj
  change qRank true (deletedDecode8 7152786) + 1 = 765
  exact D764.loss.trans (D764.final_step p)
end E8So16InstantonComplex
