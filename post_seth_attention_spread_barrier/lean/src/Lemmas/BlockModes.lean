import Lemmas.BlockDomain
def sbH (a v : Fin 4) : ℝ := if a=0 then 1 else if (if a.val=1 then decide (v.val<2) else if a.val=2 then decide (v.val%2=0) else decide (v.val=0 ∨ v.val=3)) then 1 else -1
def sbG (a : Fin 4) (u : Fin 6) : ℝ := if a=0 then 1 else if a.val=u.val/2+1 then (if u.val%2=0 then -1 else 1) else 0
set_option maxHeartbeats 2400000 in
theorem sb_block_modes : (∀ a b, (∑ v, sbH a v * sbH b v) = if a=b then 4 else 0) ∧ (∀ a b, (∑ u, sbG a u * sbG b u) = if a=b then (if a=0 then 6 else 2) else 0) ∧ (∀ a u, (∑ v, sbH a v) = if a=0 then 4*sbG a u else 0) ∧ (∀ a u, (∑ v, (if sbHit u v then (-1:ℝ) else 1)*sbH a v) = if a=0 then 0 else 4*sbG a u) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ, sbH, sbG, sbHit, Fin.isValue]
