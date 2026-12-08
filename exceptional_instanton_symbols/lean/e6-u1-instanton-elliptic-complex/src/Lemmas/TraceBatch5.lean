import Lemmas.TraceFastReplay
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
set_option maxHeartbeats 60000000
private theorem h0 : packTest (xGrid 40) = true := by decide +kernel
private theorem h1 : packTest (xGrid 41) = true := by decide +kernel
private theorem h2 : packTest (xGrid 42) = true := by decide +kernel
private theorem h3 : packTest (xGrid 43) = true := by decide +kernel
private theorem h4 : packTest (xGrid 44) = true := by decide +kernel
private theorem h5 : packTest (xGrid 45) = true := by decide +kernel
private theorem h6 : packTest (xGrid 46) = true := by decide +kernel
private theorem h7 : packTest (xGrid 47) = true := by decide +kernel
attribute [local irreducible] packTest xGrid
theorem batch5 : ∀ i : Fin 8, packTest (xGrid (Fin.ofNat 64 (40+i.val))) = true := by intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
end E6InstantonComplex.TraceGr
