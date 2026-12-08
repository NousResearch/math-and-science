import Lemmas.CentralFrozen
namespace E8So16InstantonComplex.Central
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def band (k : ℕ) := (List.range 32).all fun j => search36 frozen (Fin.ofNat 128 (32*k+j))
theorem band_zero : band 0 = true := by decide +kernel
end E8So16InstantonComplex.Central
