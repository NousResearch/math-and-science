import Lemmas.FourSyzygyHighC
import Lemmas.FourSyzygyFPart16
import Lemmas.FourSyzygyFPart17
import Lemmas.FourSyzygyFPart18
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem highD1 (n : ℕ) (lo : 8442≤n) (hi : n<8631) : test n := by
 by_cases e : n<8505
 · segmentFast fPart16
 by_cases f : n<8568
 · segmentFast fPart17
 segmentFast fPart18
end F4Sp3Sp1InstantonComplex.FourSyz
