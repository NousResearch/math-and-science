import Lemmas.FourSyzygyMiddle
import Lemmas.FourSyzygyFPart5
import Lemmas.FourSyzygyFPart6
import Lemmas.FourSyzygyFPart7
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem highA (n : ℕ) (lo : 7308≤n) (hi : n<7812) : test n := by
 by_cases e : n<7434
 · segmentFast fPart5
 by_cases e' : n<7560
 · segmentFast fPart6
 segmentFast fPart7
end F4Sp3Sp1InstantonComplex.FourSyz
