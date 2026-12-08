import Lemmas.Q4Deleted30CheckFast
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B46
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 46
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
def z := rs.zipIdx
def q := Fast.check d
theorem hxs : bucket 46 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 46 := by decide +kernel
def t := z.drop 512
theorem front (h : t.all q = true) : z.all q = true := splitAll 512 (by decide +kernel) h
end E6Sp4InstantonComplex.Q4Replay.Lane.B46
