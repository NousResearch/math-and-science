import Lemmas.Q4Deleted10Data
import Lemmas.Q4G1Chunks
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B10
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def lastRows : List (ThreeEC.Row × Nat) := eval% v.drop 400
theorem lastRowsEq : v.drop 400 = lastRows := by decide +kernel
g1_block lastRows q 0 2 8 t0
end E6Sp4InstantonComplex.Q4Replay.Lane.B10
