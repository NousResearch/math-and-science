import Lemmas.CuspDiagonalFourier
import Lemmas.CuspPolynomialFourier
namespace V7
theorem cuspProductFourier (p : ℕ) [Fact p.Prime] (hp : 3 < p) : cuspIntegralExpansion (fun z => cuspDiagonal p z) ∧ ∀ k : ℕ, cuspIntegralExpansion (fun z => (cuspRootPolynomial p z).coeff k) :=
  ⟨cuspDiagonalFourier p hp,cuspPolynomialFourier p hp⟩
end V7
