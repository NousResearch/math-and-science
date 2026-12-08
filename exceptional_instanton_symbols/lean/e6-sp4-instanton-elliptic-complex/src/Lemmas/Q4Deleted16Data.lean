import Lemmas.Q4Deleted30CheckFast
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 16
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
def z := rs.zipIdx
def q := Fast.check d
theorem hxs : bucket 16 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 16 := by decide +kernel
private theorem h0 : (z.take 256).all q = true := by decide +kernel
private theorem h1 : ((z.drop 256).take 256).all q = true := by decide +kernel
def t := (z.drop 256).drop 256
theorem front (h : t.all q = true) : z.all q = true := splitAll 256 h0 (splitAll 256 h1 h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
