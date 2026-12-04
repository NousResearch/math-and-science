import Mathlib
namespace V7
noncomputable section
abbrev R6 := Localization.Away (6 : ℤ)
def rc : R6 →+* ℂ := IsLocalization.Away.lift (6 : ℤ) (g := Int.castRingHom ℂ) (by norm_num)
def disc {K : Type*} [Field K] (a b : K) := -16*(4*a^3+27*b^2)
def jInv {K : Type*} [Field K] (a b : K) := (-48*a)^3/disc a b
def g {K : Type*} [Field K] (a b : K) := a^2*b/disc a b
def w {K : Type*} [Field K] (a b : K) := (-48)^3*864^2*a*b/disc a b
def hasse {K : Type*} [CommRing K] (p : ℕ) (a b : K) : K := ((Polynomial.X^3+Polynomial.C a*Polynomial.X+Polynomial.C b)^((p-1)/2)).coeff (p-1)
def qVar (z : ℂ) := Complex.exp (2*Real.pi*Complex.I*z)
def sig (k n : ℕ) := ∑ d ∈ n.divisors, d^k
def aa (z : ℂ) : ℂ := -(1+240*∑' n : ℕ, (sig 3 (n+1) : ℂ)* qVar z^(n+1))/48
def bb (z : ℂ) : ℂ := (1-504*∑' n : ℕ, (sig 5 (n+1) : ℂ)* qVar z^(n+1))/864
def jp (z : ℂ) := jInv (aa z) (bb z)
def branch (p : ℕ) (i : Fin (p+1)) (z : ℂ) := if i.val = p then (p : ℂ)*z else (z+i.val)/p
theorem weightIdentity {K : Type*} [Field K] (a b : K) (h : disc a b ≠ 0) : w a b * g a b = jInv a b * (jInv a b - 1728) := by
  unfold w g jInv
  field_simp [h]
  unfold disc
  ring
end
end V7
