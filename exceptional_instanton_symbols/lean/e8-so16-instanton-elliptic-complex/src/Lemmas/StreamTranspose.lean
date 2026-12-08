import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex.Stream
open Sparse QuarticSparse
abbrev Table (m : ℕ) := Std.TreeMap ℕ (Row m)
def scatter {n m} (j : Fin m) : Row n → Table m → Table m
| [], t => t
| (k,a)::l, t => let u := scatter j l t; u.insert k.val ((j,a)::u.getD k.val [])
lemma scatter_ok {n m} (j : Fin m) (x : Row n) (t : Table m) (k : Fin n) (i : Fin m) : val ((scatter j x t).getD k.val []) i = (if i=j then val x k else 0) + val (t.getD k.val []) i := by
  induction x with
  | nil => simp [scatter,val]
  | cons p l ih =>
    obtain ⟨e,z⟩ := p
    by_cases h : k=e
    · subst k; simp only [scatter,Std.TreeMap.getD_eq_getD_getElem?,Std.TreeMap.getElem?_insert,compare_eq_iff_eq,↓reduceIte,Option.getD_some,val]; simp only [Std.TreeMap.getD_eq_getD_getElem?] at ih; rw [ih]; split <;> simp_all [add_assoc]
    · have h' : compare e.val k.val ≠ .eq := by simpa [compare_eq_iff_eq,Fin.val_inj] using Ne.symm h
      simp only [scatter,Std.TreeMap.getD_eq_getD_getElem?,Std.TreeMap.getElem?_insert,h',↓reduceIte]; rw [← Std.TreeMap.getD_eq_getD_getElem?,← Std.TreeMap.getD_eq_getD_getElem?,ih]; simp [val,h]

def tab {n m} (X : Fin m → Row n) : Table m := (List.finRange m).foldr (fun j t => scatter j (X j) t) ∅
private lemma tab_aux {n m} (l : List (Fin m)) (X : Fin m → Row n) (i : Fin m) (k : Fin n) : val ((l.foldr (fun j t => scatter j (X j) t) (∅ : Table m)).getD k.val []) i = ((l.map (fun j => if i=j then val (X j) k else 0)).sum) := by
  induction l with
  | nil => simp [Std.TreeMap.getD_eq_getD_getElem?,val]
  | cons j l ih => simp only [List.foldr_cons,scatter_ok,List.map_cons,List.sum_cons,ih]
lemma tab_ok {n m} (X : Fin m → Row n) (i : Fin m) (k : Fin n) : val ((tab X).getD k.val []) i = val (X i) k := by
  rw [tab,tab_aux]; change ((List.ofFn id).map _).sum = _; rw [List.map_ofFn,List.sum_ofFn]; simp

def transposeRows {n m} (X : Fin m → Row n) := (tab X).toList.map Prod.snd
private lemma tab_key {n m} (x : Row n) (j : Fin m) (t : Table m) (k : ℕ) (h : n≤k) : (scatter j x t)[k]? = t[k]? := by
  induction x with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨e,z⟩ := p
    have hh : compare e.val k ≠ .eq := fun eq => (by omega : e.val ≠ k) (compare_eq_iff_eq.mp eq)
    simp only [scatter,Std.TreeMap.getElem?_insert,hh,↓reduceIte,ih]
private lemma out_key {n m} (X : Fin m → Row n) (k : ℕ) (h : n≤k) : (tab X)[k]? = none := by
  unfold tab; induction List.finRange m with
  | nil => simp
  | cons j l ih => simp only [List.foldr_cons,tab_key _ _ _ _ h,ih]

theorem transpose_rank {n} (x : List (Row n)) : (mat x).rank = Module.finrank ℂ (space (transposeRows x.get)) := by
  have hs : Submodule.span ℂ (Set.range (mat x).col) = space (transposeRows x.get) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro w ⟨k,rfl⟩; cases he : (tab x.get)[k.val]? with
      | none =>
        have hz : (mat x).col k = 0 := by ext i; have h := tab_ok x.get i k; rw [Std.TreeMap.getD_eq_getD_getElem?,he] at h; change (val (x.get i) k : ℂ) = 0; simp [val] at h; exact_mod_cast h.symm
        rw [hz]; exact Submodule.zero_mem _
      | some p =>
        have hm : p ∈ transposeRows x.get := List.mem_map.mpr ⟨(k.val,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr he,rfl⟩
        have eq : vec p = (mat x).col k := funext (fun i => by have h := tab_ok x.get i k; rw [Std.TreeMap.getD_eq_getD_getElem?,he] at h; exact congrArg (Int.cast : ℤ → ℂ) h)
        rw [← eq]; exact mem_space hm
    · apply space_le.mpr; intro p hp; obtain ⟨⟨k,q⟩,hq,he⟩ := List.mem_map.mp hp; subst p
      have hv := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      have hk : k<n := by by_contra! h; rw [out_key _ _ h] at hv; contradiction
      apply Submodule.subset_span; exact ⟨⟨k,hk⟩,funext (fun i => by have h := tab_ok x.get i ⟨k,hk⟩; rw [Std.TreeMap.getD_eq_getD_getElem?,hv] at h; exact congrArg (Int.cast : ℤ → ℂ) h.symm)⟩
  rw [Matrix.rank_eq_finrank_span_cols,hs]
end E8So16InstantonComplex.Stream
