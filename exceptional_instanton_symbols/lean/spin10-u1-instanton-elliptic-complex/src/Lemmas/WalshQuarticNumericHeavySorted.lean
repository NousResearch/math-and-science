import Lemmas.WalshQuarticNumericSortedA
import Lemmas.WalshQuarticNumericSortedB
namespace Spin10InstantonComplex.WQ
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
ckRank repF111762 111762 false, 16 5
ckRank repD111762 111762 true, 16 5
def nearKeys := ordSmall ++ [42129,46226,74889,78993,79506,107665,111762]
def nearValues := ordSmallValues ++ [(72,57),(72,68),(81,66),(81,77),(81,80),(72,72),(72,72)]
theorem sorted98 : nearKeys.map rp = nearValues := by
 have h1 : rp 42129 = (72,57) := Prod.ext repF72 repD57
 have h3 : rp 74889 = (81,66) := Prod.ext repF81 repD66
 have h7 : rp 111762 = (72,72) := Prod.ext repF111762 repD111762
 simp [nearKeys,nearValues,sorted91,h1,sortedA.1,h3,sortedA.2,sortedB.1,sortedB.2,h7]
end Spin10InstantonComplex.WQ
