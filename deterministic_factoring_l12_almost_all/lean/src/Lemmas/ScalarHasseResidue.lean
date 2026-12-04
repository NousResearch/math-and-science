import Lemmas.LambertCoordinate
import Lemmas.HasseOfTateCoordinate
import Lemmas.LambertTateCoordinate
namespace V7
noncomputable section
def seriesA (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) := PowerSeries.mk fun n => if n=0 then -1/48 else -5*(sig 3 n : ZMod p)
def seriesB (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) := PowerSeries.mk fun n => if n=0 then 1/864 else -7*(sig 5 n : ZMod p)/12
theorem scalarHasseResidue (p : ℕ) [Fact p.Prime] (hp : 3 < p) : hasse p (seriesA p) (seriesB p) = 1 := by
  obtain ⟨u, hu, h⟩ := lambertTateCoordinate p hp (seriesA p) (seriesB p) (by intro n; simp [seriesA, sig]) (by intro n; simp [seriesB, sig])
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom PowerSeries.C_injective p
  exact hasseOfTateCoordinate p hp _ _ u hu h
end
end V7
