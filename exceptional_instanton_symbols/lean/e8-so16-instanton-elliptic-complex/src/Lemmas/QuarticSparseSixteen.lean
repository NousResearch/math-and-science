import Lemmas.QuarticSparseBridge
namespace E8So16InstantonComplex.QuarticSparse
private def p : List (Fin Size) := [35915662,38012813,38029069,40109964,42207115,44304266,46401417,48498568,50595719,52692870,54790021,56887172,58984323,61081474,63178625,65275776]
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem rank16 (d : Bool) : ((quarticBlockZ d (![2,2,2,2,2,2,0,0] : Weight 4)).map (Int.cast : ℤ → ℂ)).rank = if d then 15 else 16 := by
  cases d <;> apply rank_of_replay _ _ p <;> decide +kernel
end E8So16InstantonComplex.QuarticSparse
