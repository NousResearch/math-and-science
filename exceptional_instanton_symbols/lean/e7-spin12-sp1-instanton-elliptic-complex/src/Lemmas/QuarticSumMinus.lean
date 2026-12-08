import Lemmas.QuarticSumFive
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] sectionSum
private theorem m0 : sectionSum false 15625 3125 = 1200 := by decide +kernel
private theorem m1 : sectionSum false 18750 3125 = 8190 := by decide +kernel
private theorem m2 : sectionSum false 21875 3125 = 14386 := by decide +kernel
private theorem m3 : sectionSum false 25000 3125 = 8190 := by decide +kernel
private theorem m4 : sectionSum false 28125 3125 = 1200 := by decide +kernel
private theorem n0 : sectionSum true 15625 3125 = 1200 := by decide +kernel
private theorem n1 : sectionSum true 18750 3125 = 8190 := by decide +kernel
private theorem n2 : sectionSum true 21875 3125 = 14370 := by decide +kernel
private theorem n3 : sectionSum true 25000 3125 = 8174 := by decide +kernel
private theorem n4 : sectionSum true 28125 3125 = 1200 := by decide +kernel
theorem minusChecks : sectionSum false 15625 15625 = 33166 ∧ sectionSum true 15625 15625 = 33134 := ⟨five_parts false 15625 3125 _ _ _ _ _ m0 m1 m2 m3 m4, five_parts true 15625 3125 _ _ _ _ _ n0 n1 n2 n3 n4⟩
end E7Spin12Sp1InstantonComplex.QuarticSumBits
