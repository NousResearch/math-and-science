import Lemmas.ForwardDrop
import Lemmas.QuarticCertificate
namespace E7Spin12Sp1InstantonComplex
theorem split_bounds (z : Fin 64 → ℂ) (hz : z ≠ 0) : 63 ≤ cRank C2a z ∧ 1884 ≤ cRank C3a z ∧ 35428 ≤ cRank C4a z := by
  apply split_bounds_of_drop _ z hz
  rw [quartic_certificate.1,quartic_certificate.2]
end E7Spin12Sp1InstantonComplex
