import Lemmas.Q4Deleted30CheckFast
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.R9B62
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 62
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
def z := rs.zipIdx
def q := Fast.check d
theorem hxs : bucket 62 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 62 := by decide +kernel
theorem f0 : (z.take 512).all q = true := by decide +kernel
def t := z.drop 512
def u := t.drop 128
def v := u.drop 96
def w := v.drop 96
def y := w.drop 64
checkRowRange f1 from (t.take 128) using q size 32 batches 3
checkRowRange f2 from (u.take 96) using q size 12 batches 7
checkRowRange f3 from (v.take 96) using q size 6 batches 15
checkRowRange f4 from (w.take 64) using q size 2 batches 31
checkRowRange f5 from y using q size 2 batches 12
private theorem hz : z.all q = true := splitAll 512 f0 (splitAll 128 f1 (splitAll 96 f2 (splitAll 96 f3 (splitAll 64 f4 f5))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem _root_.E6Sp4InstantonComplex.Q4Replay.r9del62 : deletedOK 62 := laneClose 62 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.R9B62
