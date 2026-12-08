import Lemmas.StreamRows765
namespace E8So16InstantonComplex.Stream
open Sparse
open private out_key from Lemmas.StreamTranspose
inductive Trie (α : Type) | tip | node (l : Trie α) (key : ℕ) (v : α) (r : Trie α) deriving Inhabited,Repr
namespace Trie
def find {α} : Trie α → ℕ → Option α
| tip,_ => none
| node l k v r,i => if i < k then l.find i else if k < i then r.find i else some v
def items {α} : Trie α → List (ℕ × α)
| tip => [] | node l k v r => l.items ++ (k,v)::r.items
lemma found {α} (t : Trie α) (k) (v : α) (h : t.find k = some v) : (k,v) ∈ t.items := by
  induction t with
  | tip => contradiction
  | node l j a r hl hr => rw [find] at h; simp only [items,List.mem_append,List.mem_cons]; split at h; exact Or.inl (hl h); split at h; exact Or.inr (Or.inr (hr h)); cases h; right; left; congr 1; omega
end Trie
private lemma val0 {n} (x : Row n) (k) (h : ∀ p ∈ x, p.1 ≠ k) : val x k = 0 := by
  induction x with
  | nil => rfl
  | cons p l ih => obtain ⟨i,z⟩ := p; have hh : i≠k := h _ List.mem_cons_self; simp [val,Ne.symm hh,ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))]
def leftCheck {n m} (t : Trie (Row m)) (X : Fin m → Row n) (i : Fin m) := (X i).all fun p => decide (val ((t.find p.1.val).getD []) i = val (X i) p.1)
def rightCheck {n m} [NeZero n] (t : Trie (Row m)) (X : Fin m → Row n) (q : ℕ × Row m) := decide (q.1 < n) && (t.find q.1 == some q.2) && q.2.all (fun p => decide (val (X p.1) (Fin.ofNat n q.1) = val q.2 p.1))
lemma entries {n m} [NeZero n] (t : Trie (Row m)) (X : Fin m → Row n) (hl : ∀ i, leftCheck t X i) (hr : ∀ q ∈ t.items, rightCheck t X q) (i : Fin m) (k : Fin n) : val ((t.find k.val).getD []) i = val (X i) k := by
  by_cases hx : ∃ p ∈ X i, p.1 = k
  · obtain ⟨p,hp,rfl⟩ := hx; exact of_decide_eq_true (List.all_eq_true.mp (hl i) p hp)
  · have hz := val0 (X i) k (fun p hp he => hx ⟨p,hp,he⟩); rw [hz]; cases he : t.find k.val with
    | none => rfl
    | some y => change val y i = 0; by_cases hy : ∃ p ∈ y, p.1=i
                · obtain ⟨p,hp,rfl⟩ := hy; have hh := hr _ (t.found _ _ he); simp only [rightCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hh
                  have e : Fin.ofNat n k.val = k := by simp
                  simpa [e,hz] using (hh.2 p hp).symm
                · exact val0 _ _ (fun p hp he => hy ⟨p,hp,he⟩)

theorem cert_transpose {n m} [NeZero n] (t : Trie (Row m)) (X : Fin m → Row n) (hl : ∀ i, leftCheck t X i) (hr : ∀ q ∈ t.items, rightCheck t X q) : space (transposeRows X) = space (t.items.map Prod.snd) := by
  have table_entry (k : ℕ) (v : Row m) (h : (k,v) ∈ t.items) : t.find k = some v ∧ k < n := by have hh := hr _ h; simp only [rightCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh; exact ⟨hh.1.2,hh.1.1⟩
  apply le_antisymm
  · apply space_le.mpr; intro v hv; obtain ⟨⟨k,y⟩,hy,he⟩ := List.mem_map.mp hv; subst v; have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hy
    have hk : k < n := by by_contra! h; have h0 := out_key X k h; rw [h0] at hm; contradiction
    have eq (i : Fin m) : val y i = val ((t.find k).getD []) i := by have h1 := tab_ok X i ⟨k,hk⟩; rw [Std.TreeMap.getD_eq_getD_getElem?,hm] at h1; exact h1.trans (entries _ _ hl hr _ ⟨k,hk⟩).symm
    cases h : t.find k with
    | none => have ey : vec y = 0 := by ext i; have hh := eq i; rw [h] at hh; simpa [vec,val] using congrArg (Int.cast : ℤ → ℂ) hh
              rw [ey]; exact Submodule.zero_mem _
    | some r => have ey : vec y = vec r := funext (fun i => by have hh := eq i; rw [h] at hh; exact congrArg (Int.cast : ℤ → ℂ) hh)
                rw [ey]; exact mem_space (List.mem_map.mpr ⟨(k,r),t.found _ _ h,rfl⟩)
  · apply space_le.mpr; intro v hv; obtain ⟨⟨k,y⟩,hy,he⟩ := List.mem_map.mp hv; subst v; obtain ⟨hm,hk⟩ := table_entry _ _ hy
    have eq (i : Fin m) : val y i = val ((tab X).getD k []) i := by have h1 := entries _ _ hl hr i ⟨k,hk⟩; rw [show t.find (⟨k,hk⟩ : Fin n).val = some y from hm] at h1; exact h1.trans (tab_ok X i ⟨k,hk⟩).symm
    cases h : (tab X)[k]? with
    | none => have ey : vec y = 0 := by ext i; have hh := eq i; rw [Std.TreeMap.getD_eq_getD_getElem?,h] at hh; simpa [vec,val] using congrArg (Int.cast : ℤ → ℂ) hh
              rw [ey]; exact Submodule.zero_mem _
    | some r => have ey : vec y = vec r := funext (fun i => by have hh := eq i; rw [Std.TreeMap.getD_eq_getD_getElem?,h] at hh; exact congrArg (Int.cast : ℤ → ℂ) hh)
                rw [ey]; exact mem_space (List.mem_map.mpr ⟨(k,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩)
end E8So16InstantonComplex.Stream
