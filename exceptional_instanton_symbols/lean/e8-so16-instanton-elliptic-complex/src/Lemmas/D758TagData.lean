import Lemmas.D758Table
namespace E8So16InstantonComplex.D758
open RelLoss Sparse QuarticSparse
open Lean Elab Term Meta
elab "tags758" : term => return toExpr ((build eqs 1 ∅).toList)
def tags : List (Key × ℤ) := tags758
def fast (k : Key) := (Std.TreeMap.ofList tags : Dict).getD k 0
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option Elab.async false
theorem tab_ok : (build eqs 1 ∅).toList = tags := by decide +kernel
end E8So16InstantonComplex.D758
