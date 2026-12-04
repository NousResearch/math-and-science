import Lemmas.SLTrialStartWidth
namespace V7.SL.Trial
/-- Lift the write bound of an inverse past an arbitrary initialized preguard list. -/
lemma checksWidth (is:List R) (v:Mem) (W:ℕ) (f:fits W v) (hn:0<v 0) (hw:2*(v 0).size+3≤W) : writes W (checkList is) v := by
  induction is generalizing v with
  | nil => trivial
  | cons i is ih =>
    change writes W (checkOne i) v ∧ writes W (checkList is) ((checkOne i).eval v)
    have w : writes W (checkOne i) v := by
      change (if v 48=0 then (_ ∧ _) else True);split
      · refine ⟨f i,invWidth _ _ ?_ ?_⟩ <;> simpa [Stmt.eval,Op.val,Function.update] using ‹_›
      · trivial
    have e : (checkOne i).eval v 0=v 0 := avoidsFrame _ (by rfl) _
    exact ⟨w,ih _ (measurePrice _ v W f w).1 (e.symm ▸ hn) (e.symm ▸ hw)⟩
end V7.SL.Trial
