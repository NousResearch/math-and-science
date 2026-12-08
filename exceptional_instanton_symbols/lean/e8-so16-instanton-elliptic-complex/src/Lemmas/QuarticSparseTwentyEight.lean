import Lemmas.QuarticSparseBridge
namespace E8So16InstantonComplex.QuarticSparse
private def p : List (Fin Size) := [165806595,165806722,165806849,165806976,165822978,165839361,165855744,165871873,165888256,165904512,182714883,182715010,182715137,182715264,191104003,216531459,216531586,216531713,216531840,224920579,241698819,266864782,266881038,266881800,266882308,266882562,266898945,266915328]
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem rank28 (d : Bool) : ((quarticBlockZ d (![3,1,1,1,1,1,1,1] : Weight 4)).map (Int.cast : ℤ → ℂ)).rank = if d then 21 else 28 := by
  cases d <;> apply rank_of_replay _ _ p <;> decide +kernel
end E8So16InstantonComplex.QuarticSparse
