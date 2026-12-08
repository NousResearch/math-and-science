import Lemmas.FourSyzygyLow
import Lemmas.FourSyzygyHighE
namespace F4Sp3Sp1InstantonComplex
open FourSyz
/-- The lifted 28 cubic syzygies and commuting quadratic products provide 1036 distinct, checked triangular dependencies among the 9072 canonical quartic generators. -/
theorem quartic_syzygy_upper : Module.finrank ℂ C4a ≤ 8036 := by
 apply replay_upper
 intro n
 by_cases e0 : n.val < 5040
 · exact low n.val e0
 by_cases e1 : n.val < 7308
 · exact middle n.val (by omega) e1
 by_cases e2 : n.val < 7812
 · exact highA n.val (by omega) e2
 by_cases e3 : n.val < 8127
 · exact highB n.val (by omega) e3
 by_cases e4 : n.val < 8442
 · exact highC n.val (by omega) e4
 by_cases e5 : n.val < 8631
 · exact highD1 n.val (by omega) e5
 by_cases e6 : n.val < 8820
 · exact highD2 n.val (by omega) e6
 exact highE n.val (by omega) n.isLt
end F4Sp3Sp1InstantonComplex
