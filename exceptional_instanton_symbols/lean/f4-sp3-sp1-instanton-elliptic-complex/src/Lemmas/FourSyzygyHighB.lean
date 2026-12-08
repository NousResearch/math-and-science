import Lemmas.FourSyzygyHighA
import Lemmas.FourSyzygyFPart8
import Lemmas.FourSyzygyFPart9
import Lemmas.FourSyzygyFPart10
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem highB (n : ℕ) (lo : 7812≤n) (hi : n<8127) : test n := by
 by_cases e : n<7938
 · segmentFast fPart8
 by_cases e' : n<8064
 · segmentFast fPart9
 segmentFast fPart10
end F4Sp3Sp1InstantonComplex.FourSyz
