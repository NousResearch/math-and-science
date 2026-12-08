import Lemmas.FrameThreeRecovery
import Lemmas.FrameThreeRange
import Lemmas.FrameThreeCubic
namespace F4InstantonComplex
theorem frame_three : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3 := frame_three_of_range_cubic frame3_range frame3_cubic
end F4InstantonComplex
