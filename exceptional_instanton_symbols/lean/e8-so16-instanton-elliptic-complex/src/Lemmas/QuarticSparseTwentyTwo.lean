import Lemmas.QuarticSparseBridge
namespace E8So16InstantonComplex.QuarticSparse
private def p : List (Fin Size) := [67389187,67389314,67405697,67422080,67486850,67486977,67487104,67551874,67552001,67552128,69469955,69470082,69567491,69632515,71567233,73664384,75907458,75923841,75940097,78020992,78037248,80134272]
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem rank22 (d : Bool) : ((quarticBlockZ d (![2,2,2,1,1,1,1,0] : Weight 4)).map (Int.cast : ℤ → ℂ)).rank = if d then 15 else 22 := by
  cases d <;> apply rank_of_replay _ _ p <;> decide +kernel
end E8So16InstantonComplex.QuarticSparse
