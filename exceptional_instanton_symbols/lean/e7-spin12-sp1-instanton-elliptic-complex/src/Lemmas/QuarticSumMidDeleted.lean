import Lemmas.QuarticSumFive
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] sectionSum
private theorem n0 : sectionSum true 31250 3125 = 2515 := by decide +kernel
private theorem n1 : sectionSum true 34375 3125 = 16260 := by decide +kernel
private theorem n2 : sectionSum true 37500 3125 = 26625 := by decide +kernel
private theorem n3 : sectionSum true 40625 3125 = 15509 := by decide +kernel
private theorem n4 : sectionSum true 43750 3125 = 2355 := by decide +kernel
theorem midDeleted : sectionSum true 31250 15625 = 63264 := five_parts true 31250 3125 _ _ _ _ _ n0 n1 n2 n3 n4
end E7Spin12Sp1InstantonComplex.QuarticSumBits
