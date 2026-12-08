import Lemmas.QuartWeightsPerm
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym
/-- Distinct rearrangements; repeated entries never generate repeated branches. -/
def orders : Nat → List D → List (List D)
| 0, _ => [[]]
| n+1, l => l.dedup.flatMap (fun x => (orders n (l.erase x)).map (x :: ·))
def ways : Nat → List D → Nat
| 0, _ => 1
| n+1, l => (l.dedup.map (fun x => ways n (l.erase x))).sum
lemma sum_flat {A B : Type} (l : List A) (f : A → List B) (v : B → Nat) : ((l.flatMap f).map v).sum = (l.map (fun a => ((f a).map v).sum)).sum := by induction l <;> simp_all
lemma len_flat {A B : Type} (l : List A) (f : A → List B) : (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by induction l <;> simp_all
theorem orders_length (n : Nat) (l : List D) : (orders n l).length = ways n l := by induction n generalizing l <;> simp_all [orders,ways,len_flat]
theorem orders_spec (n : Nat) (l u : List D) (hl : l.length=n) : u ∈ orders n l ↔ u.Perm l := by
  induction n generalizing l u with
  | zero => have he : l=[] := List.length_eq_zero_iff.mp hl; subst l; simp [orders]
  | succ n ih =>
    constructor
    · intro h; obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp h; have hm := List.mem_dedup.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact (List.Perm.cons x ((ih _ _ (by rw [List.length_erase_of_mem hm,hl]; omega)).mp hv)).trans (List.perm_cons_erase hm).symm
    · intro hp; cases u with
      | nil => have := hp.length_eq; simp_all
      | cons x v =>
        have hm : x ∈ l := hp.mem_iff.mp (by simp)
        apply List.mem_flatMap.mpr; refine ⟨x,List.mem_dedup.mpr hm,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
        exact (ih _ _ (by rw [List.length_erase_of_mem hm,hl]; omega)).mpr ((hp.trans (List.perm_cons_erase hm)).cons_inv)
theorem orders_nodup (n : Nat) (l : List D) : (orders n l).Nodup := by
  induction n generalizing l with
  | zero => simp [orders]
  | succ n ih =>
    apply List.nodup_flatMap.mpr; constructor
    · intro x _; apply List.Nodup.map (fun a b e => (List.cons.inj e).2); apply ih
    · apply (List.nodup_dedup l).imp; intro x y h
      apply List.disjoint_left.mpr; intro v hv hv'
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv; obtain ⟨w,_,hw⟩ := List.mem_map.mp hv'
      exact h (List.cons.inj hw).1.symm
abbrev Cell := List D × List D × D
def cellKeys (r : Cell) := (orders r.1.length r.1).flatMap (fun a => (orders r.2.1.length r.2.1).map (fun c => key (a ++ c ++ [r.2.2])))
def cellWeight (r : Cell) := ways r.1.length r.1 * ways r.2.1.length r.2.1
def cellRep (r : Cell) := key (r.1 ++ r.2.1 ++ [r.2.2])
def good (d : Bool) (r : Cell) := (d = false ∧ r.1.length + r.2.1.length ≤ 8) ∨ (r.1.length = 2 ∧ r.2.1.length = 6)
private lemma cellRank {d r} (h : good d r) {a c : List D} (ha : a.Perm r.1) (hc : c.Perm r.2.1) : blockRank d (key (a ++ c ++ [r.2.2])) = blockRank d (cellRep r) := by
  rcases h with ⟨rfl, e⟩|⟨h,k⟩
  · have hh := middle_rank false (ha.append hc) [] [r.2.2] (by simp only [List.length_nil,zero_add,List.length_append,ha.length_eq,hc.length_eq]; exact e) (Or.inl rfl)
    exact hh
  · exact perm_rank d ha hc (ha.length_eq.trans h) (hc.length_eq.trans k) _
theorem cell_sum (d : Bool) (r : Cell) (h : good d r) : ((cellKeys r).map (blockRank d)).sum = cellWeight r * blockRank d (cellRep r) := by
  have he : (cellKeys r).map (blockRank d) = (cellKeys r).map (Function.const _ (blockRank d (cellRep r))) := by
    apply List.map_congr_left; intro w hw; obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hw; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    exact cellRank h ((orders_spec _ _ _ rfl).mp ha) ((orders_spec _ _ _ rfl).mp hc)
  rw [he,List.map_const,List.sum_replicate,Nat.nsmul_eq_mul]; congr 1
  simp [cellKeys,cellWeight,orders_length,Function.const_def]
end E8E7Sp1InstantonComplex.QuartWeights
