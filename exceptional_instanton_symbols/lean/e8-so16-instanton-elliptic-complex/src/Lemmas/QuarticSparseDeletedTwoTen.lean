import Lemmas.QuarticSparseTwoSeventeen
namespace E8So16InstantonComplex.QuarticSparse
open private p from Lemmas.QuarticSparseTwoSeventeen
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
private def activeP := p.filter (fun k => k.val % 128 != 0)
private abbrev w : Weight 4 := ![2,2,2,2,2,2,2,0]
private theorem checked : Sparse.replay activeP (fastInput true w) = some 210 := by decide +kernel
theorem deleted210 : ((quarticBlockZ true w).map (Int.cast : ℤ → ℂ)).rank = 210 := fast_replay _ _ _ _ checked
end E8So16InstantonComplex.QuarticSparse
