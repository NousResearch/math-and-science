import Lemmas.WalshQuarticNumericSorted
namespace Spin10InstantonComplex.WQ
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
ckRank repF46226 46226 false, 16 5
ckRank repD46226 46226 true, 16 5
ckRank repF78993 78993 false, 20 5
ckRank repD78993 78993 true, 20 5
theorem sortedA : rp 46226 = (72,68) ∧ rp 78993 = (81,77) := ⟨Prod.ext repF46226 repD46226,Prod.ext repF78993 repD78993⟩
end Spin10InstantonComplex.WQ
