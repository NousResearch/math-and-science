import Lemmas.QuarticSparseBridge
namespace E8So16InstantonComplex.QuarticSparse
private def p : List (Fin Size) := [148963712,148979968,148996224,157417856,157434112,157450368,161612416,161677440,163709696,174326144,174342400,174358656,178585728,187039872,199493504,208142720,208158976,208175232,212402304,220856448,233310080,237764736,250088320,258477440,262672000,264769280,266882816]
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem rank27 (d : Bool) : ((quarticBlockZ d (fun _ => 1 : Weight 4)).map (Int.cast : ℤ → ℂ)).rank = if d then 0 else 27 := by
  cases d <;> apply rank_of_replay _ _ p <;> decide +kernel
end E8So16InstantonComplex.QuarticSparse
