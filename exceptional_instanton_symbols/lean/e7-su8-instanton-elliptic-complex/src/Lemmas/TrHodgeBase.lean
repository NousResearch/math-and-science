import Lemmas.TrMix
import Lemmas.TrLiteral
namespace E7Su8InstantonComplex
theorem trHodgeBase : ∃ e : TrCV ≃ₗ[ℂ] TrCV, (trComplexify su8Subspace).map (trPull e 2).toLinearMap = C2a := trBaseOfCheck trLiteral
end E7Su8InstantonComplex
