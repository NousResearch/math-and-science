import Mathlib
open Polynomial
namespace V7
noncomputable section
abbrev idxFrac (k : Type*) [Field k] := FractionRing (PowerSeries k)
theorem indexPoleInjective {k : Type*} [Field k] (A : PowerSeries k) (hA : PowerSeries.constantCoeff A ≠ 0) : let u := algebraMap (PowerSeries k) (idxFrac k); Function.Injective (eval₂RingHom (u.comp PowerSeries.C) (u A / u PowerSeries.X)) := by
  let u := algebraMap (PowerSeries k) (idxFrac k)
  have hu := IsFractionRing.injective (PowerSeries k) (idxFrac k)
  let t := PowerSeries.X (R:=k)
  have ht : u t ≠ 0 := (map_ne_zero_iff u hu).mpr PowerSeries.X_ne_zero
  apply (injective_iff_map_eq_zero _).mpr
  intro P he
  let d := P.natDegree
  let N := ∑ i ∈ Finset.range (d+1), PowerSeries.C (P.coeff i) * A^i * t^(d-i)
  have hn : N=0 := by
    apply hu;rw [map_zero]
    change P.eval₂ (u.comp PowerSeries.C) (u A/u t) = 0 at he
    rw [eval₂_eq_sum_range] at he
    have H := congrArg (fun z => z*(u t)^d) he
    rw [zero_mul,Finset.sum_mul] at H
    rw [←H]; simp only [N,map_sum,map_mul,map_pow]
    apply Finset.sum_congr rfl;intro i hi
    have hid : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
    rw [div_pow,show d = (d-i)+i from (Nat.sub_add_cancel hid).symm,pow_add]
    simp only [RingHom.comp_apply];field_simp
    rw [Nat.add_sub_cancel]
  have h := congrArg PowerSeries.constantCoeff hn
  simp only [N,map_sum,map_mul,map_pow,PowerSeries.constantCoeff_C,t,PowerSeries.constantCoeff_X,map_zero] at h
  have hs : (∑ i ∈ Finset.range (d+1), P.coeff i*(PowerSeries.constantCoeff A)^i*(0:k)^(d-i)) = P.leadingCoeff*(PowerSeries.constantCoeff A)^d := by
    rw [Finset.sum_eq_single d]; simp [d]
    · intro i hi hne; have hid : i<d := by simp only [Finset.mem_range] at hi;omega
      simp [zero_pow (show d-i ≠ 0 by omega)]
    · simp
  rw [hs] at h
  exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hA))
end
end V7
