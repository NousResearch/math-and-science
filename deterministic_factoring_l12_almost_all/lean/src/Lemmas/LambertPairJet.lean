import Mathlib
namespace V7.Lambert
theorem pairJet {R : Type*} [CommRing R] (x v : R) (hv : (1+x)*v=1) (d : ℕ) : ∃ k : R, 12*((1+x)^d+v^d-2) = 12*(d:R)^2*x^2 - 12*(d:R)^2*x^3 + ((d:R)^4+11*(d:R)^2)*x^4 + x^5*k := by
  have hlin : (1+x)+v = 2+x^2-x^3+x^4-x^5*v := by linear_combination (1-x+x^2-x^3+x^4)*hv
  have hrec (n : ℕ) : ((1+x)^(n+2)+v^(n+2)) + ((1+x)^n+v^(n+2-2)) = ((1+x)+v)*((1+x)^(n+1)+v^(n+1)) := by
    simp only [Nat.add_sub_cancel, pow_succ]
    linear_combination - ((1+x)^n+v^n)*hv
  induction d using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp; ring⟩
  | one => refine ⟨-12*v, ?_⟩; rw [pow_one,pow_one,hlin]; push_cast; ring
  | more n h j =>
    obtain ⟨k,h⟩ := h
    obtain ⟨l,j⟩ := j
    let b := ((n:R)+1)^4+11*((n:R)+1)^2
    let a := 12*((n:R)+1)^2
    refine ⟨(2+x^2-x^3+x^4)*l - k - 12*v*((1+x)^(n+1)+v^(n+1)) + (-2*a+(2*a+b)*x+(-a-b)*x^2+b*x^3), ?_⟩
    have r := hrec n
    simp only [Nat.add_sub_cancel] at r
    rw [hlin] at r
    push_cast at j ⊢
    dsimp only [a,b]
    linear_combination 12*r - h + (2+x^2-x^3+x^4)*j
end V7.Lambert
