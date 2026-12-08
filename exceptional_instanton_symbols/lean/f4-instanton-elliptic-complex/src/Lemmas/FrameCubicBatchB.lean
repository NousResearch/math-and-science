import Lemmas.FrameCubicPack
namespace F4InstantonComplex.FrameCert
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private theorem leftB : cubicPackTest 4 && cubicPackTest 5 := by decide +kernel
private theorem rightB : cubicPackTest 6 && cubicPackTest 7 := by decide +kernel
theorem cubic_batchB (i : Fin 4) : cubicPackTest (4+i.val) = true := by
  have h : cubicPackTest 4 = true ∧ cubicPackTest 5 = true := by simpa only [Bool.and_eq_true] using leftB
  have k : cubicPackTest 6 = true ∧ cubicPackTest 7 = true := by simpa only [Bool.and_eq_true] using rightB
  fin_cases i
  exact h.1
  exact h.2
  exact k.1
  exact k.2
end F4InstantonComplex.FrameCert
