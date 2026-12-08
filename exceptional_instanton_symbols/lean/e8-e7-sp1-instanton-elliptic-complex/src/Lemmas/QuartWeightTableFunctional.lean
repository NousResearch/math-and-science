import Lemmas.QuartWeightCandidateData
import Lemmas.QuartWeightRawDimension
namespace E8E7Sp1InstantonComplex.QuartWeights
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
attribute [local irreducible] records canonWeights target
lemma record_mem {d r} (h : r ∈ records d) : (r.1.1,r.2) ∈ representatives d := List.mem_map_of_mem (f:=fun p : Record => (p.1.1,p.2)) h
lemma upper_fun (d : Bool) (f : Nat → Nat) (h : ∀ w n, (w,n) ∈ representatives d → f w ≤ n) : weighted (canonWeights d) f ≤ target d := by
  rw [←candidate_weights,←totals,weighted,List.map_map]
  exact List.sum_le_sum (fun p hp => Nat.mul_le_mul_left _ (h _ _ (record_mem hp)))
lemma lower_fun (d : Bool) (f : Nat → Nat) (h : ∀ w n, (w,n) ∈ representatives d → n ≤ f w) : target d ≤ weighted (canonWeights d) f := by
  rw [←candidate_weights,←totals,weighted,List.map_map]
  exact List.sum_le_sum (fun p hp => Nat.mul_le_mul_left _ (h _ _ (record_mem hp)))
theorem equals_fun (d : Bool) (f : Nat → Nat) (h : ∀ w n, (w,n) ∈ representatives d → f w = n) : weighted (canonWeights d) f = target d := le_antisymm (upper_fun d f fun w n hw => (h w n hw).le) (lower_fun d f fun w n hw => (h w n hw).ge)
end E8E7Sp1InstantonComplex.QuartWeights
