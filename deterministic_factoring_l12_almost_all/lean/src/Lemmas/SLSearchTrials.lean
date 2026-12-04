import Lemmas.SLSearchLeaf
namespace V7.SL.Ctrl
/-- Five nested ascending scans; each invocation resets its own cursor. -/
def trials (trial : Prog) : Prog := scan 73 68 1 (scan 74 70 2 (scan 75 65 1 (scan 76 67 1 (scan 77 67 1 (leaf trial)))))
def trialValue (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (e : Mem) := firstIndex 1 (e 68) fun L => firstIndex 2 (e 70) fun s => firstIndex 1 (e 65) fun a => firstIndex 1 (e 67) fun j => firstIndex 1 (e 67) fun k => if k%2=1 then let d := f (e 67) (e 68) s a j ((k*e 66/2^(L+2))%e 66); if valid (e 66) d then some d else none else none
theorem trialsCorrect (N : ℕ) (trial : Prog) (f) (ok : TrialOK N trial f) : Spec N 73 (trials trial) (trialValue f) := by
  have K := scanCorrect 77 67 1 _ _ (by decide) (by decide) (by decide) (by decide) (leafCorrect N trial f ok)
  have J := scanCorrect 76 67 1 _ _ (by decide) (by decide) (by decide) (by decide) K
  have A := scanCorrect 75 65 1 _ _ (by decide) (by decide) (by decide) (by decide) J
  have S := scanCorrect 74 70 2 _ _ (by decide) (by decide) (by decide) (by decide) A
  have L := scanCorrect 73 68 1 _ _ (by decide) (by decide) (by decide) (by decide) S
  intro e v hN hv
  simpa +decide [trials,trialValue,leafValue,arg,Function.update_apply] using L e v hN hv
/-- Cheap divisor phase uses the same latch. -/
def divisStep : Prog := .cond 78 (.seq (.set .mod 80 66 73) (.cond 80 (.seq (cp 79 73) (.lit 78 1)) .skip)) .skip
def divs : Prog := scan 73 69 2 divisStep
def divValue (e : Mem) := firstIndex 2 (e 69) fun d => if e 66 % d = 0 then some d else none
theorem divsCorrect (N : ℕ) : Spec N 73 divs divValue := by
  have body : Spec N 74 divisStep (fun e => if e 66 % e 73 = 0 then some (e 73) else none) := by
    intro e v hN hv
    have hN' := hv 66 (by decide) (by decide)
    have hc := hv 73 (by decide) (by decide)
    by_cases hz : v 78 = 0
    · by_cases hm : v 66 % v 73 = 0
      · have fr : Agree 74 (Function.update (Function.update (Function.update v (80:Reg) (v 66 % v 73)) 79 (v 73)) 78 1) e := agreeWrite (agreeWrite (agreeWrite hv (Or.inr (by decide)) _) (Or.inr (by decide)) _) (Or.inr (by decide)) _
        simp +decide [divisStep,Stmt.eval,Op.val,hz,hm,cp,latch,← hN',← hc] at fr ⊢
        exact fr
      · have fr : Agree 74 (Function.update v (80:Reg) (v 66 % v 73)) e := agreeWrite hv (Or.inr (by decide)) _
        simpa +decide [divisStep,Stmt.eval,Op.val,hz,hm,cp,latch,← hN',← hc,Function.update_apply] using fr
    · simp [divisStep,Stmt.eval,hz,latch,hv]
  intro e v hN hv
  simpa +decide [divs,divValue,Function.update_apply] using scanCorrect 73 69 2 _ _ (by decide) (by decide) (by decide) (by decide) body e v hN hv
end V7.SL.Ctrl
