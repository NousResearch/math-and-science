import Lemmas.StreamStage512
import Lemmas.StreamStage768
import Lemmas.StreamStage1024
import Lemmas.StreamStage1280
import Lemmas.StreamStage1536
namespace E8So16InstantonComplex.D764
open Sparse E8So16InstantonComplex.Stream
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
open private b0 b1 from Lemmas.StreamStage768 in
private lemma p768 : space (sequence.take 768) = space b1 := block b0 b1 sequence 512 256 part768 (by decide +kernel) transition512
open private b0 b1 from Lemmas.StreamStage1024 in
private lemma p1024 : space (sequence.take 1024) = space b1 := block b0 b1 sequence 768 256 part1024 (by decide +kernel) p768
open private b0 b1 from Lemmas.StreamStage1280 in
private lemma p1280 : space (sequence.take 1280) = space b1 := block b0 b1 sequence 1024 256 part1280 (by decide +kernel) p1024
open private b0 b1 from Lemmas.StreamStage1536 in
lemma chainA : space (sequence.take 1536) = space b1 := block b0 b1 sequence 1280 256 part1536 (by decide +kernel) p1280
end E8So16InstantonComplex.D764
