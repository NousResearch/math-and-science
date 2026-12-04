import Lemmas.FramePairSum
namespace F4InstantonComplex.FrameCert
abbrev IJ := Fin 26 × Fin 26
def ijGrade (p : IJ) := deg p.1 ^^^ deg p.2
def allPairs : List IJ := (List.finRange 26).flatMap fun i => ((List.finRange 26).filter (i < ·)).map (i,·)
def gb (h : ℕ) := allPairs.filter (fun p => ijGrade p = h)
def coeff (p q : IJ) := fast p.1 p.2 q.1 q.2
def squareOK (h : ℕ) : Bool :=
  let l := gb h
  l.all fun p => l.all fun q => decide (((l.map fun r => coeff p r * coeff r q).sum) = 12 * coeff p q)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem squareOK_all : ∀ h : Fin 32, squareOK h.val = true := by intro h; fin_cases h <;> decide +kernel
end F4InstantonComplex.FrameCert
