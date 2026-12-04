import Lemmas.SLCore
import Lemmas.StackGuardTrial
namespace V7.SL.Trial
open GuardNat
abbrev R := Fin 64
abbrev Mem := Vec 64
abbrev Cmd := Stmt 64
def block : List Cmd → Cmd := List.foldr Stmt.seq .skip
def eReg (v:Mem) : Reg := ⟨v 50,v 51,v 52,v 53⟩
def eStep : Cmd := .cond 51 .skip (block [.set .div 54 50 51,.set .mul 54 54 53,.set .mod 54 54 0,.set .add 55 52 0,.set .sub 55 55 54,.set .mod 55 55 0,.set .mod 54 50 51,.set .copy 50 51 51,.set .copy 51 54 54,.set .copy 52 53 53,.set .copy 53 55 55])
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
macro "frameNe" : tactic => `(tactic| (intro e; subst_vars; norm_num at *))
theorem eStepReg (v:Mem) : eReg (eStep.eval v) = step (v 0) (eReg v) := by
  by_cases h : v 51 = 0 <;> simp [eStep,block,Stmt.eval,Op.val,eReg,step,h,Function.update, List.foldr]
theorem eStepFrame (v:Mem) (i:R) (hi:i.val<50) : eStep.eval v i=v i := by
  have h50 : i ≠ 50 := by frameNe
  have h51 : i ≠ 51 := by frameNe
  have h52 : i ≠ 52 := by frameNe
  have h53 : i ≠ 53 := by frameNe
  have h54 : i ≠ 54 := by frameNe
  have h55 : i ≠ 55 := by frameNe
  by_cases h:v 51=0 <;> simp [eStep,block,Stmt.eval,List.foldr,Function.update, *]
def pairCode : Cmd := .seq eStep eStep
theorem pairIter (m:ℕ) (v:Mem) : eReg ((pairCode.eval^[m]) v) = iter (v 0) m (eReg v) ∧ ∀ i:R, i.val<50 → (pairCode.eval^[m]) v i=v i := by
  induction m generalizing v with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]; obtain ⟨h,f⟩ := ih (pairCode.eval v)
    have hp (i:R) (hi:i.val<50) : pairCode.eval v i=v i := (eStepFrame _ i hi).trans (eStepFrame _ i hi)
    constructor
    · rw [h,hp 0 (by decide),iter];congr 1
      change eReg (eStep.eval (eStep.eval v)) = _
      rw [eStepReg,eStepReg,eStepFrame _ 0 (by decide)]
    · exact fun i hi => (f i hi).trans (hp i hi)
def invInit : Cmd := block [.set .copy 50 0 0,.set .mod 51 47 0,.lit 52 0,.lit 53 1,.set .len 56 0 0]
def invLoop : Cmd := .seq invInit (.rep 56 pairCode)
def invOut : Cmd := block [.lit 57 1,.set .sub 58 57 50,.set .sub 59 50 57,.set .add 58 58 59,.cond 58 (block [.lit 48 0,.set .copy 49 52 52]) (block [.lit 48 1,.set .sub 58 0 50,.cond 58 (.lit 49 0) (.set .copy 49 50 50)])]
def invCode : Cmd := .seq invLoop invOut
def invRead (v:Mem) : Except ℕ ℕ := if v 48=0 then .ok (v 49) else .error (v 49)
theorem invLoopRuns (v:Mem) : eReg (invLoop.eval v) = iter (v 0) (v 0).size ⟨v 0,v 47%v 0,0,1⟩ ∧ ∀ i:R, i.val<48 → invLoop.eval v i=v i := by
  obtain ⟨h,f⟩ := pairIter ((invInit.eval v) 56) (invInit.eval v)
  constructor
  · simpa [invLoop,Stmt.eval,invInit,block,Op.val,Function.update,List.foldr,eReg] using h
  · intro i hi;change (pairCode.eval^[_]) _ i=v i; rw [f i (by omega)]
    have h50 : i ≠ 50 := by frameNe
    have h51 : i ≠ 51 := by frameNe
    have h52 : i ≠ 52 := by frameNe
    have h53 : i ≠ 53 := by frameNe
    have h56 : i ≠ 56 := by frameNe
    simp [invInit,block,Stmt.eval,List.foldr,Function.update, *]
theorem outRuns (v:Mem) : invRead (invOut.eval v) = (if (eReg v).a=1 then .ok (eReg v).u else .error (if (eReg v).a<v 0 then (eReg v).a else 0)) := by
  have t : (1-v 50+(v 50-1)=0) ↔ v 50=1 := by omega
  have l : (v 0-v 50=0) ↔ ¬ v 50<v 0 := by omega
  by_cases a : v 50=1 <;> by_cases b : v 50<v 0 <;> simp (config := {decide := true}) only [invRead,invOut,block,Stmt.eval,Op.val,List.foldr,Function.update,↓reduceDIte,↓reduceIte,t,l,a,b,eReg,not_true_eq_false,not_false_eq_true]
theorem invRuns (v:Mem) : invRead (invCode.eval v) = inverse (v 0) (v 47) ∧ ∀ i:R, i.val<48 → invCode.eval v i=v i := by
  obtain ⟨h,f⟩ := invLoopRuns v
  constructor
  · change invRead (invOut.eval _) = _;rw [outRuns,h,f 0 (by decide)];rfl
  · intro i hi;change invOut.eval (invLoop.eval v) i=_
    have hf (w:Mem) : invOut.eval w i=w i := by
      have h48 : i ≠ 48 := by frameNe
      have h49 : i ≠ 49 := by frameNe
      have h57 : i ≠ 57 := by frameNe
      have h58 : i ≠ 58 := by frameNe
      have h59 : i ≠ 59 := by frameNe
      by_cases a : (1-w 50+(w 50-1)=0) <;> by_cases b : w 0-w 50=0 <;> simp (config := {decide := true}) only [invOut,block,Stmt.eval,Op.val,List.foldr,Function.update,↓reduceDIte,↓reduceIte,a,b,h48,h49,h57,h58,h59]
    exact (hf _).trans (f _ hi)
end V7.SL.Trial
