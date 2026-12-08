import Lemmas.Q4Buckets
namespace E6Sp4InstantonComplex.Q4Fine
/-- One write per input; membership doesn't depend on traversal order. -/
def scatter {α : Type} {m : ℕ} (key : α → Fin m) (l : List α) : Array (List α) :=
  l.foldr (fun x a => a.modify (key x).val (x :: ·)) (Array.replicate m [])
private theorem scatter_size {α : Type} {m : ℕ} (key : α → Fin m) (l : List α) : (scatter key l).size = m := by
  induction l with
  | nil => simp [scatter]
  | cons x l ih => change ((scatter key l).modify _ _).size = m; rwa [Array.size_modify]
theorem mem_scatter {α : Type} {m : ℕ} (key : α → Fin m) (l : List α) (b : Fin m) (x : α) : x ∈ ((scatter key l)[b.val]?).getD [] ↔ x ∈ l ∧ key x = b := by
  induction l with
  | nil => simp [scatter,Array.getElem?_replicate,b.isLt]
  | cons a l ih =>
    change x ∈ (((scatter key l).modify (key a).val (a :: ·))[b.val]?).getD [] ↔ _
    rw [Array.getElem?_modify]
    have h : b.val < (scatter key l).size := by rw [scatter_size]; exact b.isLt
    rw [Array.getElem?_eq_getElem h] at ih ⊢
    by_cases e : key a = b
    · simp [e] at ih ⊢; aesop
    · have hne : (key a).val ≠ b.val := by simpa only [Fin.ext_iff] using e
      simp [hne] at ih ⊢; aesop
end E6Sp4InstantonComplex.Q4Fine
