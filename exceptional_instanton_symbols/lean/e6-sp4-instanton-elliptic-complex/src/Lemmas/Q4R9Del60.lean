import Lemmas.Q4Deleted30CheckFast
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.R9B60
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 60
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
def z := rs.zipIdx
def q := Fast.check d
theorem hxs : bucket 60 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 60 := by decide +kernel
theorem f0 : (z.take 512).all q = true := by decide +kernel
def t := z.drop 512
def u := t.drop 128
def v := u.drop 80
def w := v.drop 64
checkRowRange f1 from (t.take 128) using q size 32 batches 3
checkRowRange f2 from (u.take 80) using q size 16 batches 4
checkRowRange f3 from (v.take 64) using q size 8 batches 7
checkRowRange f4 from w using q size 3 batches 17
private theorem hz : z.all q = true := splitAll 512 f0 (splitAll 128 f1 (splitAll 80 f2 (splitAll 64 f3 f4)))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem _root_.E6Sp4InstantonComplex.Q4Replay.r9del60 : deletedOK 60 := laneClose 60 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.R9B60
