import Lemmas.SLSearchScan
namespace V7.SL.Ctrl
abbrev cp (d s : Reg) : Prog := .set .copy d s s
def TrialOK (N : ℕ) (trial : Prog) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) := ∀ v : Mem, v 0 = N → trial.eval v 7 = f (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∧ ∀ i : Reg, 64 ≤ i.val → trial.eval v i = v i
def valid (N d : ℕ) : Prop := 1<d ∧ d<N ∧ d∣N
instance (N d : ℕ) : Decidable (valid N d) := inferInstanceAs (Decidable (1<d ∧ d<N ∧ d∣N))
def checkFactor : Prog := .seq (.lit 80 1) (.seq (.set .sub 81 7 80) (.cond 81 .skip (.seq (.set .sub 81 66 7) (.cond 81 .skip (.seq (.set .mod 81 66 7) (.cond 81 (.seq (cp 79 7) (.lit 78 1)) .skip))))))
lemma condAt (x i:Reg) (p q : Prog) (v : Mem) : (Stmt.cond x p q).eval v i = if v x = 0 then p.eval v i else q.eval v i := by by_cases h : v x=0 <;> simp [Stmt.eval,h]
lemma seqAt (p q : Prog) (v : Mem) : (Stmt.seq p q).eval v = q.eval (p.eval v) := rfl
lemma setAt (o : Op) (d x y i:Reg) (v : Mem) : (Stmt.set o d x y).eval v i = if i=d then o.val (v x) (v y) else v i := Function.update_apply ..
lemma litAt (d i:Reg) (n:ℕ) (v : Mem) : (Stmt.lit d n).eval v i = if i=d then n else v i := Function.update_apply ..
lemma skipAt (v:Mem) (i:Reg) : (Stmt.skip : Prog).eval v i = v i := rfl
set_option linter.unusedSimpArgs false in
theorem factorCorrect (v : Mem) (fresh : v 78 = 0) :
  (∀ i : Reg, 64 ≤ i.val → i.val < 78 → checkFactor.eval v i = v i) ∧
  latch (checkFactor.eval v) = (if valid (v 66) (v 7) then some (v 7) else none) := by
  constructor
  · intro i lo hi
    have H : i ≠ 78 ∧ i ≠ 79 ∧ i ≠ 80 ∧ i ≠ 81 := by refine ⟨?_,?_,?_,?_⟩ <;> intro he <;> subst i <;> contradiction
    obtain ⟨x,y,z,t⟩ := H
    simp +decide only [checkFactor,seqAt,condAt,setAt,litAt,skipAt,cp,ite_self,ite_false,ite_true,x,y,z,t,Op.val]
  · simp +decide only [checkFactor,seqAt,condAt,setAt,litAt,skipAt,cp,latch,valid,Nat.dvd_iff_mod_eq_zero,fresh,ite_self,ite_false,ite_true,Op.val,Nat.sub_eq_zero_iff_le]
    by_cases a : v 7 ≤ 1 <;> by_cases b : v 66 ≤ v 7 <;> by_cases c : v 66 % v 7 = 0 <;> simp_all [not_lt_of_ge,lt_of_not_ge,not_le_of_gt]
end V7.SL.Ctrl
