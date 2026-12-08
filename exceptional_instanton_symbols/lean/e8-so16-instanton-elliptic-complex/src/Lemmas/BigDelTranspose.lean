import Lemmas.BigDelPlanes
namespace E8So16InstantonComplex.BigDel
open Sparse QuarticSparse
abbrev Dct (n : ℕ) := Std.TreeMap (Fin n) Planes
def fetch {n} (d : Dct n) (k : Fin n) : Planes := d[k]?.getD []
def gather {n} (t : ℕ) : Row n → Dct n → Dct n
| [],d => d
| (k,a)::x,d => gather t x (d.insert k (join a (1 <<< t) (fetch d k)))
lemma fetch_insert {n} (d : Dct n) (k j : Fin n) (v) : fetch (d.insert j v) k = if k=j then v else fetch d k := by simp only [fetch,Std.TreeMap.getElem?_insert,compare_eq_iff_eq]; by_cases h : k=j <;> simp [h,eq_comm]
lemma gather_val {n} (t) (x : Row n) (d : Dct n) (k i) : pv (fetch (gather t x d) k) i = (if i=t then val x k else 0) + pv (fetch d k) i := by
  induction x generalizing d with
  | nil => simp [gather,val]
  | cons p xs ih => obtain ⟨j,a⟩ := p; simp only [gather,ih,fetch_insert,val]; by_cases h : k=j <;> by_cases ht : i=t <;> simp_all [join_val,Nat.one_shiftLeft,Nat.testBit_two_pow,add_assoc,add_left_comm,add_comm] <;> tauto

def table {n} : ℕ → List (Row n) → Dct n | _,[] => ∅ | t,x::xs => gather t x (table (t+1) xs)
lemma table_val {n} (t : ℕ) (xs : List (Row n)) (k : Fin n) (i : ℕ) : pv (fetch (table t xs) k) i = if t ≤ i then val ((xs[i-t]?).getD []) k else 0 := by
  induction xs generalizing t with
  | nil => simp [table,fetch,pv,val]
  | cons x xs ih => rw [table,gather_val,ih]; rcases lt_trichotomy i t with h|rfl|h
                    · simp [Nat.not_le_of_lt h,ne_of_lt h,show ¬ (t+1 ≤ i) by omega]
                    · simp
                    · have he : i-t = (i-(t+1))+1 := by omega
                      simp [Nat.le_of_lt h,Nat.succ_le_of_lt h,ne_of_gt h,he]
abbrev pvec (m : ℕ) (x : Planes) : Fin m → ℂ := fun i => (pv x i.val : ℂ)
def pspace (m : ℕ) (xs : List Planes) := Submodule.span ℂ {z | ∃ x ∈ xs, pvec m x = z}
lemma pspace_le {m xs S} : pspace m xs ≤ S ↔ ∀ x ∈ xs, pvec m x ∈ S := by simp [pspace,Submodule.span_le,Set.subset_def]
def packed {n} (xs : List (Row n)) := (table 0 xs).toList.map Prod.snd
lemma packed_rank {n} (xs : List (Row n)) : (mat xs).rank = Module.finrank ℂ (pspace xs.length (packed xs)) := by
  have he (k : Fin n) : (mat xs).col k = pvec xs.length (fetch (table 0 xs) k) := by ext i; simp [mat,Matrix.col,pvec,vec,table_val,List.get_eq_getElem]
  have hs : Submodule.span ℂ (Set.range (mat xs).col) = pspace xs.length (packed xs) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩; rw [he]; cases h : (table 0 xs)[k]? with
      | none => have hf : fetch (table 0 xs) k = [] := by simp [fetch,h]
                rw [hf]; have ez : pvec xs.length [] = 0 := by ext; simp [pvec,pv]
                rw [ez]; exact Submodule.zero_mem _
      | some z => apply pspace_le.mp le_rfl; apply List.mem_map.mpr; exact ⟨(k,z),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,by simp [fetch,h]⟩
    · apply pspace_le.mpr; intro z hz; obtain ⟨⟨k,v⟩,hp,rfl⟩ := List.mem_map.mp hz
      have hv := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
      have hf : fetch (table 0 xs) k = v := by simp [fetch,hv]
      apply Submodule.subset_span; exact ⟨k,(he k).trans (congrArg _ hf)⟩
  rw [Matrix.rank_eq_finrank_span_cols,hs]
end E8So16InstantonComplex.BigDel
