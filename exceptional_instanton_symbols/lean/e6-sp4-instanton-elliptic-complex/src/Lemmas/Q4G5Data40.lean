import Lemmas.Q4Deleted30CheckFast
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B40
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 40
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
def z := rs.zipIdx
def q := Fast.check d
theorem hxs : bucket 40 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 40 := by decide +kernel
def t := z.drop 512
checkRowRange prefix40 from (z.take 512) using q size 64 batches 7
theorem front (h : t.all q = true) : z.all q = true := splitAll 512 prefix40 h
end E6Sp4InstantonComplex.Q4Replay.Lane.B40
