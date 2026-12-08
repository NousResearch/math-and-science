import Lemmas.StreamRun
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Stream
open Sparse QuarticSparse
abbrev W := (![2,2,2,2,2,2,1,1] : Weight 4)
def genRange (k n : ℕ) := ((List.finRange 120).drop k).take n
def part (k n : ℕ) := (genRange k n).flatMap (runGen false W)
elab "candidatePart " k:num n:num : term => return toExpr (part k.getNat n.getNat)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def c00 : List (Row Size) := candidatePart 0 8
theorem part00 : part 0 8 = c00 := by decide +kernel
end E8So16InstantonComplex.Stream
