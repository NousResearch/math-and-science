import Lemmas.FrameTripleBlocks
namespace F4InstantonComplex.FrameCert
open Lean Elab Term
elab "f4_digits " n:num : term => do
  let l := gb n.getNat
  let mut v := 0
  for p in l do
    for q in l do
      let a := coeff p q
      v := v + ((a.num+3).toNat <<< (4*(26*p.1.val+q.1.val)))
  return mkNatLit v
private def table : Fin 32 → ℕ := ![f4_digits 0,f4_digits 1,f4_digits 2,f4_digits 3,f4_digits 4,f4_digits 5,f4_digits 6,f4_digits 7,f4_digits 8,f4_digits 9,f4_digits 10,f4_digits 11,f4_digits 12,f4_digits 13,f4_digits 14,f4_digits 15,f4_digits 16,f4_digits 17,f4_digits 18,f4_digits 19,f4_digits 20,f4_digits 21,f4_digits 22,f4_digits 23,f4_digits 24,f4_digits 25,f4_digits 26,f4_digits 27,f4_digits 28,f4_digits 29,f4_digits 30,f4_digits 31]
def izi (p q : IJ) : ℤ := (((table ⟨ijGrade p % 32,by omega⟩ >>> (4*(26*p.1.val+q.1.val)))%16 : ℕ) : ℤ)-3
def lookupOK (h : ℕ) := (gb h).all (fun p => (gb h).all fun q => decide (coeff p q=(izi p q:ℚ)))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem lookup_all : ∀ h : Fin 32, lookupOK h.val = true := by intro h; fin_cases h <;> decide +kernel
end F4InstantonComplex.FrameCert
