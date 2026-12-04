import Lemmas.TateCoordinateOfCubic
import Lemmas.LambertRegularCubic
namespace V7
open PowerSeries
noncomputable section
def lambertTSlice (p n : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) := if n=0 then 1+X+C (1/12 : ZMod p)*X^2 else X^2*∑ d ∈ n.divisors, C (d : ZMod p)*((1+X)^d + ((1+X : PowerSeries (ZMod p)).invOfUnit 1)^d-2)
def lambertRegularT (p : ℕ) [Fact p.Prime] : PowerSeries (PowerSeries (ZMod p)) := mk fun m => mk fun n => coeff m (lambertTSlice p n)
theorem lambertRegularT_zero (p : ℕ) [Fact p.Prime] : constantCoeff (lambertRegularT p) = 1 := by
  ext n
  simp only [lambertRegularT, constantCoeff_mk, coeff_mk, coeff_zero_eq_constantCoeff, coeff_one]
  by_cases hn : n=0 <;> simp [lambertTSlice, hn]
theorem lambertTateCoordinate (p : ℕ) [Fact p.Prime] (hp : 3 < p) (A B : PowerSeries (ZMod p)) (hA : ∀ n, coeff n A = if n=0 then -1/48 else -5*(↑(∑ d ∈ n.divisors, d^3 : ℕ) : ZMod p)) (hB : ∀ n, coeff n B = if n=0 then 1/864 else -7*(↑(∑ d ∈ n.divisors, d^5 : ℕ) : ZMod p)/12) : ∃ u : PowerSeries (PowerSeries (ZMod p)), constantCoeff u = 1 ∧ ((1+X)*derivative (X*u))^2 = 1+C A*(X*u)^4+C B*(X*u)^6 := by
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom C_injective p
  have h2 : IsUnit (2 : PowerSeries (ZMod p)) := (CharP.isUnit_natCast_iff (R := PowerSeries (ZMod p)) (n := 2) (Fact.out : Nat.Prime p)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply tateCoordinateOfCubic A B (lambertRegularT p) (lambertRegularT_zero p) h2
  apply lambertRegularCubic p hp A B hA hB
  intro m n; simp [lambertRegularT, lambertTSlice]
end
end V7
