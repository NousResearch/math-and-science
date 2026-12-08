import Lemmas.CubicAbsorption
namespace Spin10InstantonComplex
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def cWeight (p : RealGen) (b : CSlot) : ℤ :=
  let g := some p; let d := cD g; let z := b ^^^ d
  if b < z ∧ b ≠ d ∧ z ≠ d then cS g 0 * cS g z else 0
def cGram (p q : RealGen) := ∑ b : CSlot, cWeight p b * cVal 0 (some q) (cD (some p)) b (b ^^^ cD (some p))
def cMeet (p q : RealGen) := decide (p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 ∨ p.val.2 = q.val.1 ∨ p.val.2 = q.val.2)
def cExpected (p q : RealGen) : ℤ := if p = q then 15 else if cMeet p q then 1 else -1
def cInv (p q : RealGen) : ℤ := if p = q then 40 else if cMeet p q then 1 else 4
theorem cGram_eval : ∀ p q : RealGen, cGram p q = cExpected p q := by decide +kernel
theorem cGram_inv : ∀ p q : RealGen, (∑ k : RealGen, cInv p k * cExpected k q) = if q = p then 504 else 0 := by decide +kernel
end Spin10InstantonComplex
