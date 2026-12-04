import Lemmas.LambertLaurentPoleRemoval
import Lemmas.LambertDiscPrincipalPart
open PowerSeries
namespace V7.Lambert
noncomputable section
abbrev L := LaurentPolynomial ℂ
private abbrev LC := LaurentPolynomial.C (R:=ℂ)
private abbrev t (k:ℤ) : L := LaurentPolynomial.T k
def ltS (n : ℕ) : L := let z := t 1-1; if n=0 then t 1+LC (1/12)*z^2 else z^2*∑ d ∈ n.divisors, LC (d:ℂ)*(t (d:ℤ)+t (-(d:ℤ))-2)
def ltD (n : ℕ) : L := let z := t 1-1; if n=0 then -t 1*(t 1+1) else z^3*∑ d ∈ n.divisors, LC ((d:ℂ)^2)*(t (d:ℤ)-t (-(d:ℤ)))
private theorem atT (d:ℕ) : atUnit ℂ (t (d:ℤ)) = (1+X)^d ∧ atUnit ℂ (t (-(d:ℤ))) = ((1+X:PowerSeries ℂ).invOfUnit 1)^d := by
  simp only [atUnit,t,LaurentPolynomial.eval₂_T,zpow_natCast,zpow_neg, ← inv_pow,Units.val_pow_eq_pow_val]; exact ⟨rfl,rfl⟩
private theorem atC (z:ℂ) : atUnit ℂ (LC z)=C z := LaurentPolynomial.eval₂_C _ _ _
private theorem at1 : atUnit ℂ (t 1)=1+X := by simpa using (atT 1).1
theorem atS (n:ℕ) : atUnit ℂ (ltS n) = slice (1/12) n := by
  by_cases hn : n=0 <;> simp only [ltS,slice,hn,ite_true,ite_false,map_add,map_sub,map_mul,map_sum,map_pow,map_one,map_ofNat,at1, add_sub_cancel_left, (atT _).1,(atT _).2,atC]
private theorem logPair (d : ℕ) : let u : PowerSeries ℂ := 1+X; let v := u.invOfUnit 1; u * derivative (u^d+v^d-2) = (d:PowerSeries ℂ)*(u^d-v^d) := by
  let u : PowerSeries ℂ := 1+X
  let v := u.invOfUnit 1
  have hu : derivative u=1 := by simp [u]
  have huv : u*v=1 := mul_invOfUnit _ _ (by simp [u])
  have hv : derivative v= - v^2 := by
    have H := derivative_inv (torusUnit ℂ)
    change derivative v = -v^2*derivative u at H
    rwa [hu,mul_one] at H
  change u * derivative (u^d+v^d-2) = _
  cases d with
  | zero => simp [show (1+1-2: PowerSeries ℂ)=0 by ring]
  | succ k => simp only [map_add,map_sub,derivative_pow,hu,hv,show derivative (2 : PowerSeries ℂ)=0 from derivative.map_natCast 2,Nat.add_sub_cancel,Nat.cast_succ,sub_zero,mul_one]; rw [pow_succ u,pow_succ v]; linear_combination -(k+1:PowerSeries ℂ)*v^k*v*huv
private theorem cutDer (s : Finset ℕ) (u v : PowerSeries ℂ) (hp : ∀ d:ℕ, u*derivative (u^d+v^d-2)=(d:PowerSeries ℂ)*(u^d-v^d)) : X^3*(∑ d ∈ s, C ((d:ℂ)^2)*(u^d-v^d)) = u*(X*derivative (X^2*(∑ d ∈ s, C (d:ℂ)*(u^d+v^d-2)))-2*(X^2*∑ d ∈ s, C (d:ℂ)*(u^d+v^d-2))) := by
  let f (d:ℕ) := C (d:ℂ)*(u^d+v^d-2)
  have hf (d:ℕ) : u*derivative (f d) = C ((d:ℂ)^2)*(u^d-v^d) := by
    change u*derivative (C (d:ℂ)*_) = _
    rw [Derivation.leibniz,derivative_C]; simp only [smul_eq_mul,mul_zero,add_zero,map_pow,map_natCast]; linear_combination (d:PowerSeries ℂ)*(hp d)
  change X^3*_ = u*(X*derivative (X^2*(∑ d ∈ s, f d))-2*(X^2*∑ d ∈ s, f d))
  rw [Derivation.leibniz,derivative_pow,derivative_X,map_sum]
  simp only [smul_eq_mul,Nat.reduceSub,Nat.cast_ofNat,mul_one,pow_one]
  simp_rw [← hf]; rw [← Finset.mul_sum]; ring
theorem atD (n:ℕ) : atUnit ℂ (ltD n) = (1+X)*(X*derivative (slice (1/12) n)-2*slice (1/12) n) := by
  by_cases hn : n=0
  · simp only [ltD,slice,hn,ite_true,map_neg,map_mul,map_add,map_one,at1]
    simp only [derivative_pow,Derivation.leibniz,derivative_C,derivative_X,Derivation.map_one_eq_zero,smul_eq_mul,Nat.reduceSub,Nat.cast_ofNat]; ring
  · simp only [ltD,slice,hn,ite_false,map_mul,map_sub,map_sum,map_pow,map_one,at1,add_sub_cancel_left,atC,(atT _).1,(atT _).2]
    simpa only [map_pow] using (cutDer n.divisors (1+X) ((1+X : PowerSeries ℂ).invOfUnit 1) logPair)
end
end V7.Lambert
