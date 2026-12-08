import Lemmas.WalshQuarticNumericSorted
namespace Spin10InstantonComplex.WQ
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
ckRank repF79506 79506 false, 20 5
ckRank repD79506 79506 true, 20 5
ckRank repF107665 107665 false, 16 5
ckRank repD107665 107665 true, 16 5
theorem sortedB : rp 79506 = (81,80) ∧ rp 107665 = (72,72) := ⟨Prod.ext repF79506 repD79506,Prod.ext repF107665 repD107665⟩
end Spin10InstantonComplex.WQ
