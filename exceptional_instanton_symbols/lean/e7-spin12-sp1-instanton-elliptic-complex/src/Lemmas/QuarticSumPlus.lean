import Lemmas.QuarticSumFive
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] sectionSum
private theorem m0 : sectionSum false 46875 3125 = 1200 := by decide +kernel
private theorem m1 : sectionSum false 50000 3125 = 8190 := by decide +kernel
private theorem m2 : sectionSum false 53125 3125 = 14386 := by decide +kernel
private theorem m3 : sectionSum false 56250 3125 = 8190 := by decide +kernel
private theorem m4 : sectionSum false 59375 3125 = 1200 := by decide +kernel
private theorem n0 : sectionSum true 46875 3125 = 1200 := by decide +kernel
private theorem n1 : sectionSum true 50000 3125 = 8030 := by decide +kernel
private theorem n2 : sectionSum true 53125 3125 = 13484 := by decide +kernel
private theorem n3 : sectionSum true 56250 3125 = 7325 := by decide +kernel
private theorem n4 : sectionSum true 59375 3125 = 1050 := by decide +kernel
theorem plusChecks : sectionSum false 46875 15625 = 33166 ∧ sectionSum true 46875 15625 = 31089 := ⟨five_parts false 46875 3125 _ _ _ _ _ m0 m1 m2 m3 m4, five_parts true 46875 3125 _ _ _ _ _ n0 n1 n2 n3 n4⟩
end E7Spin12Sp1InstantonComplex.QuarticSumBits
