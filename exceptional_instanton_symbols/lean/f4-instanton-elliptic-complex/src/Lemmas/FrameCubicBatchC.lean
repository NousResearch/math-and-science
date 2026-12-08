import Lemmas.FrameCubicPack
namespace F4InstantonComplex.FrameCert
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private theorem leftC : cubicPackTest 8 && cubicPackTest 9 := by decide +kernel
private theorem rightC : cubicPackTest 10 && cubicPackTest 11 := by decide +kernel
theorem cubic_batchC (i : Fin 4) : cubicPackTest (8+i.val) = true := by
  have h : cubicPackTest 8 = true ∧ cubicPackTest 9 = true := by simpa only [Bool.and_eq_true] using leftC
  have k : cubicPackTest 10 = true ∧ cubicPackTest 11 = true := by simpa only [Bool.and_eq_true] using rightC
  fin_cases i
  exact h.1
  exact h.2
  exact k.1
  exact k.2
end F4InstantonComplex.FrameCert
