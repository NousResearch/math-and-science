import Lemmas.TransportEntries
namespace E6Su6Sp1InstantonComplex
noncomputable section
def trMate (g : Fin 38) : Fin 38 := if g.val < 5 then g else if h : g.val < 20 then ⟨g.val+15,by omega⟩ else if g.val < 35 then ⟨g.val-15,by omega⟩ else if g = 36 then 37 else if g = 37 then 36 else g
def trMix (g : Fin 38) : ℤ := if g.val < 5 ∨ g = 35 then 0 else if g.val < 20 ∨ g = 37 then -1 else 1
def trA (g : Fin 38) : ℤ := if (5 ≤ g.val ∧ g.val < 20) ∨ g = 36 then 2 else 0
def trB (g : Fin 38) : ℤ := if trA g = 2 then 0 else if g = 37 then 2 else -2
def trM (g : Fin 38) (i j : Fin 40) := splitEntry g i j + trMix g * splitEntry (trMate g) i j
def trOK (g : Fin 38) (i j : Fin 40) : Bool := i ≥ j || (trRe g i j == trA g * trM g i j && trIm g i j == trB g * trM g i j)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem trOK0 : ∀ i j, trOK 0 i j = true := by decide +kernel
end
end E6Su6Sp1InstantonComplex
