import Lemmas.Q4Deleted30CheckFast
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B20
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 20
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
def z := rs.zipIdx
def q := Fast.check d
theorem hxs : bucket 20 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 20 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B20
