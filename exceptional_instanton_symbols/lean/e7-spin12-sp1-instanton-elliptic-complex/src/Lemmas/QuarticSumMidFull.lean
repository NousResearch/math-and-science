import Lemmas.QuarticSumFive
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] sectionSum
private theorem m0 : sectionSum false 31250 3125 = 2515 := by decide +kernel
private theorem m1 : sectionSum false 34375 3125 = 16420 := by decide +kernel
private theorem m2 : sectionSum false 37500 3125 = 27537 := by decide +kernel
private theorem m3 : sectionSum false 40625 3125 = 16420 := by decide +kernel
private theorem m4 : sectionSum false 43750 3125 = 2515 := by decide +kernel
theorem midFull : sectionSum false 31250 15625 = 65407 := five_parts false 31250 3125 _ _ _ _ _ m0 m1 m2 m3 m4
end E7Spin12Sp1InstantonComplex.QuarticSumBits
