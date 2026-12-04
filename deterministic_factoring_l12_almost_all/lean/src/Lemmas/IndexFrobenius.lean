import Mathlib
open Polynomial
namespace V7
noncomputable section
lemma idxPSFrob (p : ℕ) [Fact p.Prime] (A : PowerSeries (ZMod p)) : (PowerSeries.expand p (Fact.out : p.Prime).ne_zero) A = A^p := by
  letI : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom PowerSeries.C_injective p
  let E := PowerSeries.expand (R:=ZMod p) p (Fact.out : p.Prime).ne_zero
  let F := frobenius (PowerSeries (ZMod p)) p
  have hP (P : Polynomial (ZMod p)) : E (P : PowerSeries (ZMod p)) = F (P : PowerSeries (ZMod p)) := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => simp only [Polynomial.coe_add,map_add,hf,hg]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial];simp only [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,map_mul,map_pow]
      simp only [E,PowerSeries.expand_C,PowerSeries.expand_X,F,frobenius_def]
      rw [←map_pow,ZMod.pow_card]
  ext n
  let P := (PowerSeries.trunc (n+1)) A
  have hdiv : PowerSeries.X^(n+1) ∣ A-(P:PowerSeries (ZMod p)) := PowerSeries.X_pow_dvd_iff.mpr (fun k hk => by rw [map_sub,PowerSeries.coeff_coe_trunc_of_lt hk,sub_self])
  obtain ⟨B,hB⟩ := hdiv
  have hf (G:PowerSeries (ZMod p) →+* PowerSeries (ZMod p)) (h : G PowerSeries.X = PowerSeries.X^p) : (PowerSeries.coeff n) (G A) = (PowerSeries.coeff n) (G (P:PowerSeries (ZMod p))) := by
    apply sub_eq_zero.mp
    rw [←map_sub,←map_sub,hB,map_mul,map_pow,h,←pow_mul]
    apply PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n
    have := (Fact.out : p.Prime).pos
    nlinarith
  exact (hf E.toRingHom (PowerSeries.expand_X ..)).trans ((congrArg (PowerSeries.coeff n) (hP P)).trans (hf F rfl).symm)
end
end V7
