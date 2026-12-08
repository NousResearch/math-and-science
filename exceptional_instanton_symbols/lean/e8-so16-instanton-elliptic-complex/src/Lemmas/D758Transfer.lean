import Lemmas.D758Loss
import Lemmas.FullQuarticAssembly
namespace E8So16InstantonComplex.D758
open private fullCode canon from Lemmas.FullQuarticAssembly
set_option maxHeartbeats 1000000
private theorem hwm : Monotone w := by change ∀ a b, a ≤ b → w a ≤ w b; decide +kernel
private theorem hp : quarticPredict w = 765 := by decide +kernel
theorem transfer : qRank false w = qRank false (![2,2,2,2,2,2,1,1] : Weight 4) := by
  have h := (canon w hwm (by rw [hp]; decide)).2; rw [hp] at h
  exact h.trans (congrArg (qRank false) (by decide +kernel))
end E8So16InstantonComplex.D758
