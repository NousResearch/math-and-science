import Lemmas.SLInitSqrt
namespace V7.SL.Init
theorem sqrtTraceWidth (v:R) (k:ℕ) : let x := v 80; let w := step.eval^[k] (prep.eval v); w 80=x ∧ w 85=2 ∧ w 81 ≤ x+1 ∧ w 82 ≤ x+1 ∧ (w 81+w 82).size ≤ x.size+2 ∧ (mid w * mid w).size ≤ 2*(x.size+1) := by
  simpa only [evalStep,evalPrep] using InitPortable.sqrtTraceWidth v k
end V7.SL.Init
