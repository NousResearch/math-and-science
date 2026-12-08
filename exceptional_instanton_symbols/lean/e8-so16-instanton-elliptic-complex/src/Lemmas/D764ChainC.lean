import Lemmas.StreamStage2704
import Lemmas.StreamStage2928
import Lemmas.StreamStage3152
import Lemmas.D764ChainB
namespace E8So16InstantonComplex.D764
open Sparse E8So16InstantonComplex.Stream
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
open private b0 b1 from Lemmas.StreamStage2704 in
private lemma p2704 : space (sequence.take 2704) = space b1 := block b0 b1 sequence 2480 224 part2704 (by decide +kernel) chainB
open private b0 b1 from Lemmas.StreamStage2928 in
private lemma p2928 : space (sequence.take 2928) = space b1 := block b0 b1 sequence 2704 224 part2928 (by decide +kernel) p2704
open private b0 b1 from Lemmas.StreamStage3152 in
lemma chainC : space (sequence.take 3152) = space b1 := block b0 b1 sequence 2928 224 part3152 (by decide +kernel) p2928
end E8So16InstantonComplex.D764
