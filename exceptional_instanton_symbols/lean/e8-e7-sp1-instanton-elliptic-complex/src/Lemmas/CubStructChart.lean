import Lemmas.CubicRankGate
namespace E8E7Sp1InstantonComplex.CubStruct
open Replay
abbrev Acc := Std.TreeMap ℕ ℤ
def value (t : Acc) (n : ℕ) : ℤ := t[n]?.getD 0
def changeAt (t : Acc) (k : ℕ) (u : ℤ) := let a := value t k + u; if a=0 then t.erase k else t.insert k a
private theorem at_change (t : Acc) (k n : ℕ) (u : ℤ) : value (changeAt t k u) n = (if k=n then u else 0)+value t n := by
  unfold changeAt; dsimp only; split <;> rename_i h
  · by_cases he : k=n
    · subst n; simp only [value] at *; simp; omega
    · simp [value,Std.TreeMap.getElem?_erase,he]
  · by_cases he : k=n
    · subst n; simp [value,add_comm]
    · simp [value,Std.TreeMap.getElem?_insert,he]
def addRow (u : ℤ) (r : Sparse.Row) (t : Acc) := r.foldl (fun s p => changeAt s p.1 (u*p.2)) t
private theorem at_addRow (u : ℤ) (r : Sparse.Row) (t : Acc) (j : ℕ) : value (addRow u r t) j = u * Sparse.val r j + value t j := by
  induction r generalizing t with
  | nil => simp [addRow,Sparse.val]
  | cons p r ih => rw [show addRow u (p::r) t = addRow u r (changeAt t p.1 (u*p.2)) by rfl,ih,at_change]; change _ = u * ((if p.1=j then p.2 else 0) + Sparse.val r j) + _; split <;> ring
def accVec (t : Acc) : ℕ → ℂ := fun j => value t j
theorem vec_addRow (u : ℤ) (r : Sparse.Row) (t : Acc) : accVec (addRow u r t) = (u:ℂ) • Sparse.vec r + accVec t := by funext j; simp [accVec,at_addRow,Sparse.vec,smul_eq_mul]
private theorem vec_empty : accVec ∅ = 0 := by funext n; simp [accVec,value]
def assemble (l : List (ℤ × Sparse.Row)) (t : Acc) := l.foldl (fun s p => addRow p.1 p.2 s) t
private theorem unwind (S : Submodule ℂ (ℕ → ℂ)) (l : List (ℤ × Sparse.Row)) (hh : ∀ p ∈ l, Sparse.vec p.2 ∈ S) (t : Acc) (h : accVec (assemble l t) ∈ S) : accVec t ∈ S := by
  induction l generalizing t with
  | nil => exact h
  | cons p l ih =>
    have hp := ih (fun q hq => hh q (List.mem_cons_of_mem _ hq)) (addRow p.1 p.2 t) h
    rw [vec_addRow] at hp; exact (S.add_mem_iff_right (S.smul_mem _ (hh p List.mem_cons_self))).mp hp
def chartOK (m : U) (l : List (ℤ × Sparse.Row)) := (assemble l (addRow 2 (row3 false 133 m.val) ∅)).isEmpty
/-- A zero sparse signed combination with pivot coefficient 2 eliminates the distinguished cubic source. -/
theorem chart_sound (m : U) (S : Submodule ℂ (ℕ → ℂ)) (l : List (ℤ × Sparse.Row)) (hl : ∀ p ∈ l, Sparse.vec p.2 ∈ S) (h : chartOK m l = true) : Sparse.vec (row3 false 133 m.val) ∈ S := by
  have hz : accVec (assemble l (addRow 2 (row3 false 133 m.val) ∅)) = 0 := by funext j; simp [accVec,value,Std.TreeMap.getElem?_of_isEmpty h]
  have hh := unwind S l hl _ (hz ▸ S.zero_mem)
  rw [vec_addRow,vec_empty,add_zero] at hh
  exact (S.smul_mem_iff (by norm_num : ((2:ℤ):ℂ)≠0)).mp hh
end E8E7Sp1InstantonComplex.CubStruct
