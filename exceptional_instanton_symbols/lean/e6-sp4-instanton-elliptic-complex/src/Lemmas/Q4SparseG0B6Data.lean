import Lemmas.Q4SparseCheck
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B6
open ThreeEC Q4Checkpoint
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 6
def rs : List Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% treeData (groupData 3)
def z := rs.zipIdx
def q := MG0.check d
theorem hxs : bucket 6 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 6 := by decide +kernel
theorem front : (z.take 512).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B6
