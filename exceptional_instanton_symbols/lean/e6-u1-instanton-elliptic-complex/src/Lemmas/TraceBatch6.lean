import Lemmas.TraceFastReplay
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
set_option maxHeartbeats 60000000
private theorem h0 : packTest (xGrid 48) = true := by decide +kernel
private theorem h1 : packTest (xGrid 49) = true := by decide +kernel
private theorem h2 : packTest (xGrid 50) = true := by decide +kernel
private theorem h3 : packTest (xGrid 51) = true := by decide +kernel
private theorem h4 : packTest (xGrid 52) = true := by decide +kernel
private theorem h5 : packTest (xGrid 53) = true := by decide +kernel
private theorem h6 : packTest (xGrid 54) = true := by decide +kernel
private theorem h7 : packTest (xGrid 55) = true := by decide +kernel
attribute [local irreducible] packTest xGrid
theorem batch6 : ∀ i : Fin 8, packTest (xGrid (Fin.ofNat 64 (48+i.val))) = true := by intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
end E6InstantonComplex.TraceGr
