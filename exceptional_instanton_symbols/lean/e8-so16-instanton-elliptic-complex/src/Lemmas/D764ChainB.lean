import Lemmas.StreamStage1792
import Lemmas.StreamStage2032
import Lemmas.StreamStage2256
import Lemmas.StreamStage2480
import Lemmas.D764Chain
namespace E8So16InstantonComplex.D764
open Sparse E8So16InstantonComplex.Stream
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
open private b0 b1 from Lemmas.StreamStage1792 in
private lemma p1792 : space (sequence.take 1792) = space b1 := block b0 b1 sequence 1536 256 part1792 (by decide +kernel) chainA
open private b0 b1 from Lemmas.StreamStage2032 in
private lemma p2032 : space (sequence.take 2032) = space b1 := block b0 b1 sequence 1792 240 part2032 (by decide +kernel) p1792
open private b0 b1 from Lemmas.StreamStage2256 in
private lemma p2256 : space (sequence.take 2256) = space b1 := block b0 b1 sequence 2032 224 part2256 (by decide +kernel) p2032
open private b0 b1 from Lemmas.StreamStage2480 in
lemma chainB : space (sequence.take 2480) = space b1 := block b0 b1 sequence 2256 224 part2480 (by decide +kernel) p2256
end E8So16InstantonComplex.D764
