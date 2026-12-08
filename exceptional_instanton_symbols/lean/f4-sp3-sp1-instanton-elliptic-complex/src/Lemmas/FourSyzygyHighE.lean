import Lemmas.FourSyzygyHighD2
import Lemmas.FourSyzygyFPart22
import Lemmas.FourSyzygyFPart23
import Lemmas.FourSyzygyFPart24
import Lemmas.FourSyzygyFPart25
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem highE (n : ℕ) (lo : 8820≤n) (hi : n<9072) : test n := by
 by_cases e : n<8883
 · segmentFast fPart22
 by_cases f : n<8946
 · segmentFast fPart23
 by_cases g : n<9009
 · segmentFast fPart24
 segmentFast fPart25
end F4Sp3Sp1InstantonComplex.FourSyz
