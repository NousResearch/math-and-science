import Lemmas.CuspTransportS
namespace V7
theorem cuspProductInvariance (p : ℕ) [Fact p.Prime] (hp : 3 < p) : cuspSLInvariant (fun z => cuspDiagonal p z) ∧ ∀ k : ℕ, cuspSLInvariant (fun z => (cuspRootPolynomial p z).coeff k) :=
  cuspInvarianceOfTransport p (by omega) (cuspTransportS p hp) (cuspTransportT p hp)
end V7
