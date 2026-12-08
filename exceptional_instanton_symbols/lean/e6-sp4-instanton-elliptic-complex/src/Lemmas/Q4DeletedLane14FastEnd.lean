import Lemmas.Q4DeletedLane14D
import Lemmas.Q4Deleted30CheckFast
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B14
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def lastQ := Fast.check d
g1_block y lastQ 328 8 13 lastFastRange
private theorem emptyEnd : (y.drop 432).all lastQ = true := by decide +kernel
private theorem hl : (y.drop 328).all lastQ = true := lastFastRange emptyEnd
theorem lastFast : (y.drop 328).all q = true := (congrArg (fun f => (y.drop 328).all f) (Fast.check_eq d)).symm.trans hl
end E6Sp4InstantonComplex.Q4Replay.Lane.B14
