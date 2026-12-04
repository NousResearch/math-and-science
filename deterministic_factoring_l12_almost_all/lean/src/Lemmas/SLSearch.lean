import Lemmas.SLSearchTrials
import Lemmas.SLSearchLatch
namespace V7.SL.Ctrl
/-- Read N,U,n from 0..2, root and H from 64,65. Reset latch and compute all counts. -/
def prepare : Prog := .seq (cp 66 0) (.seq (cp 67 1) (.seq (cp 68 2) (.seq (.lit 80 1) (.seq (.set .sub 70 65 80) (.seq (.set .sub 71 64 67) (.seq (.set .sub 69 64 71) (.seq (.set .sub 69 69 80) (.seq (.lit 78 0) (.lit 79 0)))))))))
def trialPhase (trial : Prog) : Prog := .cond 71 .skip (trials trial)
/-- Recheck the latched candidate, including the direct-divisor phase. -/
def finish : Prog := .seq (.cond 78 (.lit 7 0) (cp 7 79)) (.seq (.lit 78 0) (.seq checkFactor (.cond 78 (.lit 0 0) (cp 0 79))))
def searchProg (trial : Prog) : Prog := .seq prepare (.seq divs (.seq (trialPhase trial) finish))
theorem finishCorrect (v : Mem) : finish.eval v 0 = let d := (latch v).getD 0; if valid (v 66) d then d else 0 := by
  let d := (latch v).getD 0
  let w := Function.update (Function.update v (7:Reg) d) 78 0
  have hw : w 78 = 0 := Function.update_self ..
  have hx : w 7 = d := by simp +decide [w]
  have hn : w 66 = v 66 := by simp +decide [w]
  have checked := (factorCorrect w hw).2
  rw [hx,hn] at checked
  have eqn : finish.eval v 0 = (latch (checkFactor.eval w)).getD 0 := by
    simp only [finish,seqAt]
    have heq : (Stmt.lit 78 0).eval ((Stmt.cond 78 (.lit 7 0) (cp 7 79)).eval v) = w := by by_cases h : v 78 = 0 <;> simp [Stmt.eval,w,d,latch,Op.val,h]
    rw [heq]
    by_cases h : checkFactor.eval w 78 = 0 <;> simp [Stmt.eval,latch,Op.val,h]
  change finish.eval v 0 = if valid (v 66) d then d else 0
  rw [eqn,checked]
  by_cases h : valid (v 66) d <;> simp [h]
theorem firstWithCorrect (v : Mem) (trial : Prog) (f) (ok : TrialOK (v 0) trial f) (hH : v 65 = (v 2)^6) : (searchProg trial).eval v 0 = GuardNat.firstWith f (v 0) (v 1) (v 2) (v 64) := by
  let e := prepare.eval v
  have pre : e 66 = v 0 ∧ e 67 = v 1 ∧ e 68 = v 2 ∧ e 64 = v 64 ∧ e 65 = (v 2)^6 ∧ e 70 = (v 2)^6-1 ∧ e 71 = v 64 - v 1 ∧ e 69 = min (v 1) (v 64)-1 ∧ latch e = none := by
    simp +decide [e,prepare,seqAt,setAt,litAt,Op.val,cp,latch,hH];omega
  obtain ⟨pn,pu,psz,pr,ph,ph1,pex,pmin,pl⟩ := pre
  obtain ⟨vf,vl⟩ := divsCorrect (v 0) e e pn (fun _ _ _ => rfl)
  rw [pl,Option.none_or] at vl
  have gate := vf 71 (by decide) (by decide)
  rw [pex] at gate
  let z := (trialPhase trial).eval (divs.eval e)
  have outcome : Agree 73 z e ∧ latch z = (divValue e).or (if v 64 ≤ v 1 then none else trialValue f e) := by
    by_cases h : v 64 ≤ v 1
    · have h0 : divs.eval e 71 = 0 := by omega
      simp [z,trialPhase,Stmt.eval,h0,h,vf,vl]
    · have h1 : divs.eval e 71 ≠ 0 := by omega
      obtain ⟨tf,tl⟩ := trialsCorrect (v 0) trial f ok e _ pn vf
      simp [z,trialPhase,Stmt.eval,h1,h,tf,tl,vl]
  have zn := (outcome.1 66 (by decide) (by decide)).trans pn
  change finish.eval z 0 = _
  rw [finishCorrect,zn,outcome.2]
  simpa only [divValue,trialValue,pn,pu,psz,ph,ph1,pmin,valid] using GuardNat.firstWithLatch f (v 0) (v 1) (v 2) (v 64)
end V7.SL.Ctrl
