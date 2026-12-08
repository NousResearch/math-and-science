import Lemmas.QuartLargeData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Lower327
open Large
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def a : Nat := eval% selected false 11491669780810 509
def b : Nat := eval% selected false 11558172635528 509
def q : Array Nat := eval% matrix false 11491669780810 509 327
def r : Array Nat := eval% matrix false 11558172635528 509 327
private theorem hA : ∀ i : Fin 327, test false 11491669780810 a q 327 509 i.val = true := by decide +kernel
private theorem hB : ∀ i : Fin 327, test false 11558172635528 b r 327 509 i.val = true := by decide +kernel
theorem lowerBoth : 327 ≤ Module.finrank ℂ (Sparse.space (quartBlock false 11491669780810)) ∧ 327 ≤ Module.finrank ℂ (Sparse.space (quartBlock false 11558172635528)) := ⟨conclude hA,conclude hB⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.Lower327
