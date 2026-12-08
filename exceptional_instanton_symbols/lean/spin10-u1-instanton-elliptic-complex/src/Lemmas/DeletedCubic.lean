import Lemmas.DeletedBlocks
import Lemmas.SparseRankTest
import Lemmas.SparseRankKeys
namespace Spin10InstantonComplex
open SparseRank
abbrev DSlot := Fin 32
abbrev DKey := DSlot × DSlot
def dX (q : DSlot) (r : DKey) := q ^^^ (r.1 ^^^ r.2)
def dOK (q : DSlot) (r : DKey) : Prop := 0 < dX q r ∧ dX q r < r.1 ∧ r.1 < r.2
instance (q r) : Decidable (dOK q r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def dRows (q : DSlot) : List DKey := ((List.finRange 32) ×ˢ (List.finRange 32)).filter (fun r => decide (dOK q r))
def dGens : List SG := none :: (List.finRange 10).flatMap (fun i => (List.finRange 10).filterMap fun j => if h : i < j then some (some ⟨(i,j),h⟩) else none)
def dVal (a : DSlot) (g : SG) (x y z : DSlot) : ℤ := if a = x then delEntry g y z else if a = y then - delEntry g x z else if a = z then delEntry g x y else 0
def dCol (q : DSlot) (g : SG) : Col DKey := ofRows (dRows q) (fun r => dVal (q ^^^ baseXor g) g (dX q r) r.1 r.2)
private def dk (q : DSlot) (r : DelFiber 3 q) : DKey := ((delLift r.val).val 1,(delLift r.val).val 2)
private theorem dsol (q : DSlot) (r : DelFiber 3 q) : dX q (dk q r) = (delLift r.val).val 0 := by
  have h : (delLift r.val).val 0 ^^^ ((delLift r.val).val 1 ^^^ (delLift r.val).val 2) = q := by simpa [rowXor] using r.property
  exact (congrArg (· ^^^ ((dk q r).1 ^^^ (dk q r).2)) h.symm).trans (delXor_invol _ _)
private theorem dmem (q : DSlot) (r : DKey) : r ∈ dRows q ↔ dOK q r := by rcases r with ⟨i,j⟩; simp [dRows,List.mem_product]
private theorem dok (q : DSlot) (r : DelFiber 3 q) : dOK q (dk q r) := by
  unfold dOK; rw [dsol]; exact ⟨Fin.succ_pos _,(delLift r.val).2 (by decide : (0:Fin 3)<1),(delLift r.val).2 (by decide : (1:Fin 3)<2)⟩
private theorem dcomplete (q : DSlot) (r : DKey) (h : dOK q r) : r ∈ Set.range (dk q) := by
  let t : IncTuple 3 := ⟨![dX q r,r.1,r.2],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact h.2.1; exact h.2.2)⟩
  have hn (i) : t.val i ≠ 0 := ne_of_gt (h.1.trans_le (t.2.monotone (Fin.zero_le i)))
  have ht : rowXor t.val = q := by change (q ^^^ (r.1 ^^^ r.2)) ^^^ (r.1 ^^^ (r.2 ^^^ 0)) = q; rw [Fin.xor_zero,delXor_invol]
  let s := delLower t hn
  have hs : delLift s = t := delLift_lower _ _
  refine ⟨⟨s,by rw [hs]; exact ht⟩,?_⟩
  unfold dk; simp only [hs]; rfl
private theorem dbase (g : SG) (t : IncTuple 2) : baseZ g t = delEntry g (t.val 0) (t.val 1) := by exact_mod_cast (baseZ_cast g t).trans (delEntry_base g t).symm
private theorem dvalue (a : DSlot) (g : SG) (t : IncTuple 3) : tailZ 1 (a,g) t = dVal a g (t.val 0) (t.val 1) (t.val 2) := by
  simp only [tailZ,wedgeZ,dbase,Function.comp_apply]
  change (∑ j : Fin 3, _) = _; rw [Fin.sum_univ_three]
  change (-1:ℤ)^0 * (if a = t.val 0 then 1 else 0) * delEntry g (t.val 1) (t.val 2) + (-1:ℤ)^1 * (if a = t.val 1 then 1 else 0) * delEntry g (t.val 0) (t.val 2) + (-1:ℤ)^2 * (if a = t.val 2 then 1 else 0) * delEntry g (t.val 0) (t.val 1) = _
  have e01 := t.2.injective.ne (by decide : (0:Fin 3) ≠ 1); have e02 := t.2.injective.ne (by decide : (0:Fin 3) ≠ 2); have e12 := t.2.injective.ne (by decide : (1:Fin 3) ≠ 2)
  by_cases h0 : a = t.val 0 <;> by_cases h1 : a = t.val 1 <;> by_cases h2 : a = t.val 2 <;> simp_all [dVal]
theorem deletedCubic_block (q : DSlot) : ((delBlockZ 0 q).map (fun z : ℤ => (z:ℂ))).rank = rank (dGens.map (dCol q)) := by
  have nodup : (dRows q).Nodup := (List.nodup_finRange 32).product (List.nodup_finRange 32) |>.filter _
  apply rank_matrix_keys ℂ _ (dk q) (dCol q) dGens (by decide +kernel)
  · intro g r; rw [dCol,coord_ofRows _ nodup,ite_eq_left ((dmem ..).mpr (dok q r)),dsol]
    exact_mod_cast (dvalue (q ^^^ baseXor g) g (delLift r.val)).symm
  · intro g r hr; rw [dCol,coord_ofRows _ nodup,ite_eq_right]; exact fun hm => hr (dcomplete q r ((dmem ..).mp hm))
end Spin10InstantonComplex
