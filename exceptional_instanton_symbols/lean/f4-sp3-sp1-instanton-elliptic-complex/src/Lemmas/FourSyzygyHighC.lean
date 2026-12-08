import Lemmas.FourSyzygyHighB
import Lemmas.FourSyzygyFPart11
import Lemmas.FourSyzygyFPart12
import Lemmas.FourSyzygyFPart13
import Lemmas.FourSyzygyFPart14
import Lemmas.FourSyzygyFPart15
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem highC (n : ℕ) (lo : 8127≤n) (hi : n<8442) : test n := by
 by_cases e : n<8190
 · segmentFast fPart11
 by_cases e' : n<8253
 · segmentFast fPart12
 by_cases e'' : n<8316
 · segmentFast fPart13
 by_cases e''' : n<8379
 · segmentFast fPart14
 segmentFast fPart15
end F4Sp3Sp1InstantonComplex.FourSyz
