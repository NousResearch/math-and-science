import Lemmas.SLSearchOrder
namespace V7.SL.Ctrl
abbrev Reg := Fin 96
abbrev Mem := Reg → ℕ
def Agree (t : ℕ) (v e : Mem) := ∀ i : Reg, 64 ≤ i.val → i.val < t → v i = e i
def latch (v : Mem) : Option ℕ := if v 78 = 0 then none else some (v 79)
theorem agreeWrite {t : ℕ} {v e : Mem} {r : Reg} (h : Agree t v e) (out : r.val < 64 ∨ t ≤ r.val) (z : ℕ) : Agree t (Function.update v r z) e := by
  intro i hi ht
  rw [Function.update_of_ne (by rintro rfl;omega : i ≠ r)]
  exact h i hi ht
theorem agreeExtend {c : Reg} {v e : Mem} (a : Agree c.val v e) : Agree (c.val+1) v (Function.update e c (v c)) := by
  intro i hi ht
  by_cases h : i=c
  · subst i;simp
  · rw [Function.update_of_ne h]; apply a i hi;have : i.val ≠ c.val := (Fin.ext_iff.not).mp h;omega
theorem agreeDrop {c : Reg} {v e : Mem} {z : ℕ} (a : Agree (c.val+1) v (Function.update e c z)) : Agree c.val v e := by
  intro i hi ht
  rw [a i hi (by omega),Function.update_of_ne (by rintro rfl;omega : i ≠ c)]
theorem latchWrite {v : Mem} {r : Reg} (h : (78:Reg) ≠ r) (j : (79:Reg) ≠ r) (z : ℕ) : latch (Function.update v r z) = latch v := by simp [latch, Function.update_of_ne h,Function.update_of_ne j]
end V7.SL.Ctrl
