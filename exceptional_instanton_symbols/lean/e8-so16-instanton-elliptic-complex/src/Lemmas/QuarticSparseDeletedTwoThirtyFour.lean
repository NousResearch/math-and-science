import Lemmas.QuarticSparseTwoSixtyNine
namespace E8So16InstantonComplex.QuarticSparse
private def p := p269.filter (fun k => k.val % 128 != 0) ++ [187073153,187089409,187105665,187121921,189154050,189235457,220889729,220905985,220922241,220938497,222970626,223052033,237798017,237814273,237830529,237846785,239878914,239960321]
private abbrev w : Weight 4 := ![2,2,2,2,1,1,1,1]
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
private theorem checked : scan p ((fastInput true w).map boxed) = some 234 := by decide +kernel
theorem deleted234 : ((quarticBlockZ true w).map (Int.cast : ℤ → ℂ)).rank = 234 := scan_rank _ _ _ _ checked
end E8So16InstantonComplex.QuarticSparse
