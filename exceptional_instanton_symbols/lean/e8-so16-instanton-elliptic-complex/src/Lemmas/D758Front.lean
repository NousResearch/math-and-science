import Lemmas.DelMediumSound
open Lean Elab Term Meta
namespace E8So16InstantonComplex.D758
open Sparse QuarticSparse
abbrev w : Weight 4 := ![1,2,2,2,2,2,2,3]
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
def chunk (a n : ℕ) := (((List.finRange 120).drop a).take n).flatMap (runGen true w)
elab "big758lit " i:num n:num : term => return toExpr (chunk i.getNat n.getNat)
def x0 : List (Row Size) := big758lit 0 2
theorem front : chunk 0 2 = x0 := by decide +kernel
end E8So16InstantonComplex.D758
