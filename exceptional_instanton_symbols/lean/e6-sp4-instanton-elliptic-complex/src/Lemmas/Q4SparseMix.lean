import Lemmas.ThreeEC
namespace E6Sp4InstantonComplex.Q4Merge
open ThreeEC
def emit (k : Nat) (v : Int) (s : Row) : Row := if v=0 then s else (k,v)::s
def Above (k : Nat) (s : Row) : Prop := ∀ p ∈ s, k < p.1
def Ord (s : Row) : Prop := s.Pairwise (fun a b => a.1 < b.1)
def orderedFrom (k : Nat) : Row → Bool
  | [] => true
  | (j,_)::xs => decide (k<j) && orderedFrom j xs
def ordered : Row → Bool
  | [] => true
  | (k,_)::xs => orderedFrom k xs
private theorem ord_from (k : Nat) (s : Row) (h : orderedFrom k s = true) : Above k s ∧ Ord s := by
  induction s generalizing k with
  | nil => simp [Above,Ord]
  | cons p s ih =>
    rcases p with ⟨j,w⟩
    obtain ⟨hkj,hjs⟩ := Bool.and_eq_true_iff.mp h
    have hj : k < j := of_decide_eq_true hkj
    obtain ⟨ha,ho⟩ := ih j hjs
    refine ⟨?_,List.pairwise_cons.mpr ⟨ha,ho⟩⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl|hs
    · exact hj
    · exact lt_trans hj (ha _ hs)
private theorem ord_of {s : Row} (h : ordered s = true) : Ord s := by
  cases s with
  | nil => exact .nil
  | cons p s => exact List.pairwise_cons.mpr (ord_from p.1 s h)
private theorem above_bump {k j : Nat} {s : Row} (h : k<j) (hs : Above k s) (w : Int) : Above k (bump j w s) := by
  induction s with
  | nil => intro p hp; simp only [bump] at hp; split at hp <;> simp_all
  | cons e s ih =>
    rcases e with ⟨l,v⟩
    have hl := hs (l,v) (by simp)
    have ht : Above k s := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    have hi := ih ht
    intro p hp
    simp only [bump] at hp
    split_ifs at hp <;> (try simp only [List.mem_cons] at hp) <;> grind [Above]
private theorem above_add {k : Nat} (a : Int) (r s : Row) (hr : Above k r) (hs : Above k s) : Above k (addS a r s) := by
  induction r with
  | nil => exact hs
  | cons p r ih => exact above_bump (hr p (by simp)) (ih (fun q hq => hr q (by simp [hq]))) _
private theorem bump_first (k : Nat) (w : Int) (s : Row) (h : Above k s) : bump k w s = emit k w s := by
  cases s with
  | nil => rfl
  | cons p s =>
    rcases p with ⟨j,v⟩
    have hj : k<j := h (j,v) (by simp)
    simp [bump,emit,hj,ne_of_lt hj]
private theorem fixed_head (a : Int) (r s : Row) (k : Nat) (w : Int) (h : Above k r) : addS a r ((k,w)::s) = (k,w)::addS a r s := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨j,v⟩ := e
    have hj : k<j := h (j,v) (by simp)
    change bump j _ (addS a r ((k,w)::s)) = (k,w)::bump j _ (addS a r s)
    rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp [bump,ne_of_gt hj,not_lt_of_gt hj]
def scale (b : Int) : Row → Row
  | [] => []
  | (j,w)::s => emit j (b*w) (scale b s)
private theorem scale_eq (b : Int) (s : Row) (hs : Ord s) : scale b s = addS b s [] := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨j,w⟩ := p
    obtain ⟨ha,ho⟩ := List.pairwise_cons.mp hs
    change emit j _ (scale b s) = bump j _ (addS b s [])
    rw [ih ho,bump_first _ _ _ (above_add _ _ _ ha (by simp [Above]))]
private theorem scale_ord (b : Int) (s : Row) (hs : Ord s) : Ord (scale b s) := by
  induction s with
  | nil => exact .nil
  | cons p s ih =>
    obtain ⟨j,w⟩ := p
    obtain ⟨ha,ho⟩ := List.pairwise_cons.mp hs
    simp only [scale,emit]; split
    · exact ih ho
    · refine List.pairwise_cons.mpr ⟨?_,ih ho⟩
      rw [scale_eq _ _ ho]; exact above_add _ _ _ ha (by simp [Above])
def merge (a : Int) : Nat → Row → Row → Row
  | 0,r,s => addS a r s
  | _+1,[],s => s
  | _+1,r,[] => scale a r
  | f+1,(k,v)::r,(j,w)::s =>
    if k < j then emit k (a*v) (merge a f r ((j,w)::s)) else if j < k then (j,w)::merge a f ((k,v)::r) s else emit j (a*v+w) (merge a f r s)
private theorem merge_eq (a : Int) (f : Nat) (r s : Row) (hr : Ord r) (hs : Ord s) : merge a f r s = addS a r s := by
  induction f generalizing r s with
  | zero => rfl
  | succ f ih =>
    cases r with
    | nil => rfl
    | cons p r =>
      obtain ⟨k,v⟩ := p
      cases s with
      | nil => exact scale_eq _ _ hr
      | cons q s =>
        obtain ⟨j,w⟩ := q
        obtain ⟨hra,hro⟩ := List.pairwise_cons.mp hr
        obtain ⟨hsa,hso⟩ := List.pairwise_cons.mp hs
        simp only [merge]
        split <;> rename_i h
        · rw [ih _ _ hro hs]; symm
          apply bump_first; apply above_add _ _ _ hra
          intro p hp; rcases List.mem_cons.mp hp with rfl|hp
          · exact h
          · exact lt_trans h (hsa _ hp)
        · split <;> rename_i h'
          · rw [ih _ _ hr hso,fixed_head a ((k,v)::r) s j w (by
              intro p hp; rcases List.mem_cons.mp hp with rfl|hp
              · exact h'
              · exact lt_trans h' (hra _ hp))]
          · have he : k=j := by omega
            subst k
            change emit j _ _ = bump j _ (addS a r ((j,w)::s))
            rw [ih _ _ hro hso,fixed_head _ _ _ _ _ hra]
            simp [bump,emit]
def mixSafe (a : Int) (r : Row) (b : Int) (s : Row) := if ordered r && ordered s then merge a 1024 r (scale b s) else addS a r (addS b s [])
theorem mix_correct (a b : Int) (r s : Row) : mixSafe a r b s = addS a r (addS b s []) := by
  unfold mixSafe; split <;> rename_i h
  · obtain ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp h
    rw [merge_eq _ _ _ _ (ord_of hr) (scale_ord _ _ (ord_of hs)),scale_eq _ _ (ord_of hs)]
  · rfl
end E6Sp4InstantonComplex.Q4Merge
