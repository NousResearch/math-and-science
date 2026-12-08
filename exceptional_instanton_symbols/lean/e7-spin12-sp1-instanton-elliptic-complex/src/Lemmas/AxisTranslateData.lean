import Lemmas.AxisSparse
namespace E7Spin12Sp1InstantonComplex
namespace AxisTable
def flip (q : Fin 6) (i : Fin 64) := i ^^^ Fin.ofNat 64 (2^q.val)
private theorem flip2 : ∀ q i, flip q (flip q i) = i := by decide +kernel
def perm (q : Fin 6) : Equiv.Perm (Fin 64) := ⟨flip q, flip q, flip2 q, flip2 q⟩
private def mask (q : Fin 6) : ℕ := if q.val=0 then 0 else 1 ^^^ (1 <<< q.val)
def gen (q : Fin 6) (g : Fin 69) : Fin 69 := Fin.ofNat 69 (if g.val<6 ∨ g.val=66 then g.val else if g.val<66 then let a := g.val-6; 6+4*(a/4)+(a%4 ^^^ (2*sbit (mask q) (uv g).1+sbit (mask q) (uv g).2)) else 67+((g.val-67) ^^^ (if q.val=0 then 1 else 0)))
private def negs (q : Fin 6) : ℕ := ([516508834063867445247,590295805960726248508,18014397435756485,585684190328155537462,73515638540461932497,590295810358638542878] : List ℕ).getD q.val 0
def sign (q : Fin 6) (g : Fin 69) := paritySign (sbit (negs q) g.val)
def cert (q : Fin 6) := ∀ (g : Fin 69) (j : Fin 64), destIx g (flip q j) = flip q (destIx (gen q g) j) ∧ coeff g (flip q j) = sign q g * coeff (gen q g) j
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
private theorem skewCol : ∀ (g : Fin 69) (j : Fin 64), destIx g (destIx g j) = j ∧ coeff g (destIx g j) = -coeff g j := by decide +kernel
theorem skew (g : Fin 69) (i j : Fin 64) : splitEntry g i j = -splitEntry g j i := by
  simp only [entry]
  by_cases h : i = destIx g j
  · subst i; simp [(skewCol g j).1,(skewCol g j).2]
  · have h' : j ≠ destIx g i := by intro hh; subst j; exact h (skewCol g i).1.symm
    simp [h,h']
end AxisTable
end E7Spin12Sp1InstantonComplex
