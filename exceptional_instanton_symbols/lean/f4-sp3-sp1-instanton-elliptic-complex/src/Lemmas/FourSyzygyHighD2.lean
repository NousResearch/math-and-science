import Lemmas.FourSyzygyHighD1
import Lemmas.FourSyzygyFPart19
import Lemmas.FourSyzygyFPart20
import Lemmas.FourSyzygyFPart21
import Lemmas.FourSyzygyFPart21b
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem highD2 (n : ℕ) (lo : 8631≤n) (hi : n<8820) : test n := by
 by_cases e : n<8694
 · segmentFast fPart19
 by_cases f : n<8757
 · segmentFast fPart20
 by_cases g : n<8778
 · segmentFast fPart21
 segmentFast fPart21b
end F4Sp3Sp1InstantonComplex.FourSyz
