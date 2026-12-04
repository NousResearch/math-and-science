import Lemmas.SLSearchFactor
namespace V7.SL.Ctrl
/-- Copy the saved values to the trial ABI, reloading inputs even after a destructive trial. -/
def feed : Prog := .seq (cp 0 66) (.seq (cp 1 67) (.seq (cp 2 68) (.seq (cp 3 74) (.seq (cp 4 75) (.seq (cp 5 76) (.seq (.lit 80 2) (.seq (.set .add 80 73 80) (.seq (.set .pow2 80 80 80) (.seq (.set .mul 6 77 66) (.seq (.set .div 6 6 80) (.set .mod 6 6 66)))))))))))
def arg (e : Mem) := (e 77 * e 66 / 2^(e 73+2)) % e 66
def leafValue (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (e : Mem) := if e 77 % 2 = 1 then let d := f (e 67) (e 68) (e 74) (e 75) (e 76) (arg e); if valid (e 66) d then some d else none else none
def leaf (trial : Prog) : Prog := .cond 78 (.seq (.lit 80 2) (.seq (.set .mod 80 77 80) (.cond 80 .skip (.seq feed (.seq trial checkFactor))))) .skip
set_option linter.unusedSimpArgs false
/-- Full memory equality is deliberately not required from trial. -/
theorem leafCorrect (N : ℕ) (trial : Prog) (f) (ok : TrialOK N trial f) : Spec N 78 (leaf trial) (leafValue f) := by
  intro e v hN hv
  have known (i : Reg) (a : 64 ≤ i.val := by decide) (b : i.val < 78 := by decide) := hv i a b
  by_cases z : v 78 = 0
  · by_cases odd : v 77 % 2 = 1
    · let w := Function.update (Function.update v (80:Reg) 2) 80 (v 77 % 2)
      have l : (leaf trial).eval v = checkFactor.eval (trial.eval (feed.eval w)) := by simp +decide [leaf,Stmt.eval,Op.val,w,Function.update_apply,z,odd]
      have ff : ∀ i : Reg, 64 ≤ i.val → i.val < 80 → (feed.eval w) i = v i := by
        intro i a b
        have hs : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 80 := by refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> subst i <;> contradiction
        rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h80⟩
        simp [feed,seqAt,setAt,litAt,w,cp,Function.update_apply,h0,h1,h2,h3,h4,h5,h6,h80]
      have inputs : let t := feed.eval w; t 0 = v 66 ∧ t 1 = v 67 ∧ t 2 = v 68 ∧ t 3 = v 74 ∧ t 4 = v 75 ∧ t 5 = v 76 ∧ t 6 = arg v := by simp +decide [feed,seqAt,setAt,litAt,Op.val,arg,w,cp,Function.update_apply]
      obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := inputs
      obtain ⟨res,fr⟩ := ok (feed.eval w) (h0.trans ((known 66).trans hN))
      have frame (i : Reg) (a : 64 ≤ i.val) (b : i.val < 80) := (fr i a).trans (ff i a b)
      have vf := factorCorrect (trial.eval (feed.eval w)) ((frame 78 (by decide) (by decide)).trans z)
      rw [l]
      refine ⟨fun i a b => (vf.1 i a b).trans ((frame i a (by omega)).trans (hv i a b)), ?_⟩
      rw [vf.2,frame 66 (by decide) (by decide),res,h1,h2,h3,h4,h5,h6]
      simp [latch,z,leafValue,arg,← known 77,← known 66,← known 67,← known 68,← known 73,← known 74,← known 75,← known 76,odd]; split <;> simp_all
    · have even : v 77 % 2 = 0 := (Nat.mod_two_eq_zero_or_one _).resolve_right odd
      have l : (leaf trial).eval v = Function.update (Function.update v 80 2) 80 0 := by simp +decide [leaf,Stmt.eval,Op.val,Function.update_apply,z,even]
      rw [l]
      refine ⟨agreeWrite (agreeWrite hv (Or.inr (by decide)) _) (Or.inr (by decide)) _, ?_⟩
      simp +decide [latch,z,leafValue,← known 77,odd,Function.update_apply]
  · simp [leaf,Stmt.eval,z,latch,hv]
end V7.SL.Ctrl
