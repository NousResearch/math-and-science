import Lemmas.StreamStage3280
import Lemmas.StreamStage3408
import Lemmas.StreamStage3536
import Lemmas.D764ChainC
namespace E8So16InstantonComplex.D764
open Sparse E8So16InstantonComplex.Stream
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
open private b0 b1 from Lemmas.StreamStage3280 in
private lemma p3280 : space (sequence.take 3280) = space b1 := block b0 b1 sequence 3152 128 part3280 (by decide +kernel) chainC
open private b0 b1 from Lemmas.StreamStage3408 in
private lemma p3408 : space (sequence.take 3408) = space b1 := block b0 b1 sequence 3280 128 part3408 (by decide +kernel) p3280
open private b0 b1 from Lemmas.StreamStage3536 in
lemma chainD : space (sequence.take 3536) = space b1 := block b0 b1 sequence 3408 128 part3536 (by decide +kernel) p3408
end E8So16InstantonComplex.D764
