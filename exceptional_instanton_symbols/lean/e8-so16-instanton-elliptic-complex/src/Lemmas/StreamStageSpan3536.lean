import Lemmas.StreamStage512
import Lemmas.StreamStage768
import Lemmas.StreamStage1024
import Lemmas.StreamStage1280
import Lemmas.StreamStage1536
import Lemmas.StreamStage1792
import Lemmas.StreamStage2032
import Lemmas.StreamStage2256
import Lemmas.StreamStage2480
import Lemmas.StreamStage2704
import Lemmas.StreamStage2928
import Lemmas.StreamStage3152
import Lemmas.StreamStage3280
import Lemmas.StreamStage3408
import Lemmas.StreamStage3536
namespace E8So16InstantonComplex.Stream
open Sparse
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
def basis3536 : List (Row 816) := candidateBasis765 3536
theorem span3536 : space (sequence.take 3536) = space basis3536 := by
  have s1 := block _ _ sequence 512 256 part768 (by decide +kernel) transition512
  have s2 := block _ _ sequence 768 256 part1024 (by decide +kernel) s1
  have s3 := block _ _ sequence 1024 256 part1280 (by decide +kernel) s2
  have s4 := block _ _ sequence 1280 256 part1536 (by decide +kernel) s3
  have s5 := block _ _ sequence 1536 256 part1792 (by decide +kernel) s4
  have s6 := block _ _ sequence 1792 240 part2032 (by decide +kernel) s5
  have s7 := block _ _ sequence 2032 224 part2256 (by decide +kernel) s6
  have s8 := block _ _ sequence 2256 224 part2480 (by decide +kernel) s7
  have s9 := block _ _ sequence 2480 224 part2704 (by decide +kernel) s8
  have s10 := block _ _ sequence 2704 224 part2928 (by decide +kernel) s9
  have s11 := block _ _ sequence 2928 224 part3152 (by decide +kernel) s10
  have s12 := block _ _ sequence 3152 128 part3280 (by decide +kernel) s11
  have s13 := block _ _ sequence 3280 128 part3408 (by decide +kernel) s12
  exact block _ _ sequence 3408 128 part3536 (by decide +kernel) s13
end E8So16InstantonComplex.Stream
