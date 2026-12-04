import Lemmas.LambertCubicTransfer
import Lemmas.LambertPairJet
open PowerSeries
namespace V7.Lambert
noncomputable section
def sigS (k n : ℕ) : ℂ := ↑(∑ d ∈ n.divisors, d^k : ℕ)
def sigQ (k : ℕ) : PowerSeries ℂ := mk (sigS k)
theorem sliceExp (n : ℕ) : ∃ r : PowerSeries ℂ, slice (1/12 : ℂ) n = (if n=0 then 1+X+C (1/12 : ℂ)*X^2 else 0)+C (sigS 3 n)*X^4-C (sigS 3 n)*X^5+C ((sigS 5 n + 11*sigS 3 n)/12)*X^6 +X^7*r := by
  classical
  by_cases hn : n=0
  · subst n; exact ⟨0, by simp [slice,sigS]⟩
  simp only [slice, hn, ↓reduceIte, zero_add]
  let v := (1+X : PowerSeries ℂ).invOfUnit 1
  have hv : (1+X)*v=1 := mul_invOfUnit _ _ (by simp)
  choose k hk using pairJet (X : PowerSeries ℂ) v hv
  let w := C (1/12 : ℂ)
  have hw : w*12=1 := by
    have e := congrArg (C : ℂ →+* PowerSeries ℂ) (show (1/12 : ℂ)*12=1 by norm_num)
    simpa only [map_mul,map_one,map_ofNat] using e
  have hd (d : ℕ) : C (d:ℂ)*((1+X)^d+v^d-2) = C ((d:ℂ)^3)*X^2-C ((d:ℂ)^3)*X^3+C (((d:ℂ)^5+11*(d:ℂ)^3)/12)*X^4+X^5*(w*(d:PowerSeries ℂ)*k d) := by
    rw [div_eq_mul_inv]
    simp only [map_natCast,map_pow,map_mul,map_add,map_ofNat]
    rw [← one_div (12:ℂ)]
    change _ = _ - _ + (((d:PowerSeries ℂ)^5+11*(d:PowerSeries ℂ)^3)*w)*_ + _
    linear_combination (w*(d:PowerSeries ℂ))*(hk d) - ((d:PowerSeries ℂ)*((1+X)^d+v^d-2) - (d:PowerSeries ℂ)^3*X^2 + (d:PowerSeries ℂ)^3*X^3)* (hw)
  refine ⟨∑ d ∈ n.divisors, w*(d:PowerSeries ℂ)*k d, ?_⟩
  change X^2*(∑ d ∈ n.divisors, C (d:ℂ)*((1+X)^d+v^d-2)) = _
  simp_rw [hd]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sigS, Nat.cast_sum, Nat.cast_pow, ← Finset.sum_div, ← Finset.mul_sum]
  ring
end
end V7.Lambert
