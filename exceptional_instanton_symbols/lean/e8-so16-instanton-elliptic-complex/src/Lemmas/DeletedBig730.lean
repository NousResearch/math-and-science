import Lemmas.Del730FinalStep
import Lemmas.Del730FinalRank
import Lemmas.Del730Upper
namespace E8So16InstantonComplex
open Sparse E8So16InstantonComplex.Stream Del730
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
private lemma span730 : space (small.take 730) = space b730 := block b660 b730 small 660 70 last_step rep660 s660
private lemma lower730 : 730 ≤ Module.finrank ℂ (space cut) := by
  have sub : space (small.take 730) ≤ space small := by
    apply space_le.mpr; intro v hv
    apply mem_space; rw [← List.take_append_drop 730 small]; exact List.mem_append_left _ hv
  have h := Submodule.finrank_mono (sub.trans included)
  rwa [span730,final_rank] at h
theorem deleted_big730 : qRank true (deletedDecode8 4793481) = 730 := literal.trans (Nat.le_antisymm upper lower730)
end E8So16InstantonComplex
