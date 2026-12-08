import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
abbrev QcWeight := Fin 8 → ℤ
def qcInc (s : List ℕ) (u : Fin 8) : ℤ := if s.contains u.val then 1 else 0
def qcVar (i : Fin 70) : QcWeight := qcInc (sList i)
def qcGen (g : Fin 63) (u : Fin 8) : ℤ := if g.val < 7 then 1 else 1 + (if u.val = (rootPair g).2 then 1 else 0) - (if u.val = (rootPair g).1 then 1 else 0)
private theorem comp (s : List ℕ) (u : Fin 8) : 1 - qcInc (compList s) u = qcInc s u := by
  by_cases h : u.val ∈ s <;> simp [qcInc,compList,h,u.isLt]
private theorem rep (a b : ℕ) (s t : List ℕ) (k : ℤ) (e : replaceElem a b s = some (t,k)) (u : Fin 8) : 1 - qcInc t u + qcInc s u = 1 + (if u.val = b then 1 else 0) - (if u.val = a then 1 else 0) := by
  unfold replaceElem at e; split at e <;> try contradiction
  rename_i hbs; split at e
  · rename_i he; cases e; subst b; ring
  · split at e <;> try contradiction
    rename_i has; cases e; simp only [Bool.not_eq_true', Bool.eq_false_iff] at hbs has
    simp_all only [List.contains_iff_mem]
    by_cases h1 : u.val=a <;> by_cases h2 : u.val=b <;> by_cases h3 : u.val ∈ s <;> by_cases h4 : u.val<a <;> by_cases h5 : a<u.val <;> simp_all [qcInc,List.mem_filter] <;> omega
theorem qc_entry_profile (g : Fin 63) (i j : Fin 70) (h : splitEntry g i j ≠ 0) : qcVar i + qcVar j = qcGen g := by
  unfold splitEntry at h; dsimp only at h; have hn := right_ne_zero_of_mul h
  funext u; change qcInc (sList i) u + qcInc (sList j) u = _
  rw [←comp (sList i) u]; by_cases hd : g.val < 7
  · simp only [ite_eq_left hd] at hn; split at hn <;> simp_all [qcGen]
  · simp only [ite_eq_right hd] at hn
    cases he : replaceElem (rootPair g).1 (rootPair g).2 (sList j) with
    | none => simp [he] at hn
    | some p =>
      obtain ⟨t,k⟩ := p; simp only [he] at hn
      by_cases ht : t = compList (sList i)
      · subst t; simpa only [qcGen,ite_eq_right hd] using rep _ _ _ _ _ he u
      · simp [ht] at hn
end E7Su8InstantonComplex
