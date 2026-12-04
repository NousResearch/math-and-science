import Lemmas.SLInitPortable
namespace V7.SL.InitPortable
local infixr:60 " ;; " => Code.seq
lemma eLit (d i:Fin 96) (n:ℕ) (v:R) : (Code.lit d n).eval v i = if i=d then n else v i := Function.update_apply ..
lemma eSet (op:IOp) (d x y i:Fin 96) (v:R) : (Code.set op d x y).eval v i = if i=d then op.val (v x) (v y) else v i := Function.update_apply ..
lemma eCond (d i:Fin 96) (a b:Code) (v:R) : (Code.cond d a b).eval v i = if v d=0 then a.eval v i else b.eval v i := by by_cases h : v d=0 <;> simp [Code.eval,h]
lemma eSeq (a b:Code) (v:R) : (a ;; b).eval v = b.eval (a.eval v) := rfl
def step : Code := .set .add 83 81 82 ;; .set .div 83 83 85 ;; .set .mul 84 83 83 ;; .set .sub 84 84 80 ;; .cond 84 (.set .copy 81 83 83) (.set .copy 82 83 83)
abbrev mid (v:R) := (v 81 + v 82) / v 85
set_option linter.unusedSimpArgs false
macro "port_step" : tactic => `(tactic| simp +decide only [step,eSeq,eCond,eSet,IOp.val,mid,Nat.sub_eq_zero_iff_le,ite_true,ite_false,ite_self, *])
theorem step_lo (v:R) : step.eval v 81 = if mid v * mid v ≤ v 80 then mid v else v 81 := by port_step
theorem step_hi (v:R) : step.eval v 82 = if mid v * mid v ≤ v 80 then v 82 else mid v := by port_step
theorem step_frame (v:R) (i:Fin 96) (h1:i≠81) (h2:i≠82) (h3:i≠83) (h4:i≠84) : step.eval v i=v i := by port_step
theorem iter_low (k:ℕ) (v:R) (h2:v 85=2) : (step.eval^[k] v) 81 = GuardNat.bisect (v 80) k (v 81) (v 82) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih _ ((step_frame v 85 (by decide) (by decide) (by decide) (by decide)).trans h2), step_frame v 80 (by decide) (by decide) (by decide) (by decide), GuardNat.bisect, step_lo,step_hi]
    simp only [mid,h2];split <;> rename_i hh <;> simp [hh]
theorem iter_frame (k:ℕ) (v:R) (i:Fin 96) (h1:i≠81) (h2:i≠82) (h3:i≠83) (h4:i≠84) : (step.eval^[k] v) i=v i := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,step_frame _ _ h1 h2 h3 h4]
def prep : Code := .lit 81 0 ;; .lit 85 1 ;; .set .add 82 80 85 ;; .lit 85 2 ;; .set .len 86 80 80
def sqrtProg : Code := prep ;; .rep 86 step
macro "port_prep" : tactic => `(tactic| simp +decide only [prep,eSeq,eLit,eSet,IOp.val,ite_true,ite_false, *])
theorem sqrtCorrect (v:R) : sqrtProg.eval v 81 = (v 80).sqrt := by
  change (step.eval^[(prep.eval v) 86] (prep.eval v)) 81 = _
  rw [iter_low _ _ (by port_prep)]
  simpa +decide only [GuardNat.isqrt,prep,eSeq,eLit,eSet,IOp.val,ite_true,ite_false] using GuardNat.isqrt_eq (v 80)
theorem sqrtFrame (v:R) (i:Fin 96) (h : i.val < 81 ∨ 86 < i.val) : sqrtProg.eval v i = v i := by
  have hn (j:Fin 96) (hj : 81 ≤ j.val ∧ j.val ≤ 86) : i≠j := by intro e;subst j;omega
  change (step.eval^[(prep.eval v) 86] (prep.eval v)) i = _
  rw [iter_frame _ _ _ (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))]
  simp (disch := apply hn;decide) only [prep,eSeq,eLit,eSet,if_neg]
def preCode : Code := .set .copy 80 0 0 ;; sqrtProg
def argCode : Code := .set .copy 64 81 81 ;; .set .len 2 0 0 ;; .set .len 87 2 2 ;; .set .mul 80 2 87 ;; sqrtProg
def cutCode (D : ℕ) : Code := .lit 87 D ;; .set .mul 87 87 81 ;; .set .pow2 1 87 87
def hCode : Code := .set .mul 87 2 2 ;; .set .mul 87 87 2 ;; .set .mul 65 87 87
def initProg (D : ℕ) : Code := preCode ;; argCode ;; cutCode D ;; hCode
macro "port_asm" : tactic => `(tactic| simp +decide (disch := first | assumption | decide) only [preCode,argCode,cutCode,hCode,eSeq,eLit,eSet,sqrtCorrect,sqrtFrame,IOp.val,ite_true,ite_false, *])
lemma preSpec (v:R) : (preCode.eval v) 0=v 0 ∧ (preCode.eval v) 81=(v 0).sqrt := by constructor <;> port_asm
lemma argSpec (v:R) : let w := argCode.eval v; w 0=v 0 ∧ w 2=(v 0).size ∧ w 64=v 81 ∧ w 81=((v 0).size*(v 0).size.size).sqrt := by dsimp only;repeat' constructor <;> port_asm
lemma postSpec (D : ℕ) (v:R) : let w := ((cutCode D) ;; hCode).eval v; w 0=v 0 ∧ w 1=2^(D*v 81) ∧ w 2=v 2 ∧ w 64=v 64 ∧ w 65=(v 2)^6 := by dsimp only;repeat' constructor <;> port_asm <;> ring
theorem initCorrect (D : ℕ) (v:R) : let w := (initProg D).eval v; w 0 = v 0 ∧ w 1 = V7.cutoff D (v 0) ∧ w 2 = (v 0).size ∧ w 64 = (v 0).sqrt ∧ w 65 = (v 0).size^6 := by
  obtain ⟨p,q⟩ := preSpec v
  obtain ⟨a,b,c,d⟩ := argSpec (preCode.eval v)
  obtain ⟨t1,t2,t3,t4,t5⟩ := postSpec D (argCode.eval (preCode.eval v))
  dsimp only
  simp only [initProg,eSeq] at t1 t2 t3 t4 t5 ⊢
  simp only [t1,t2,t3,t4,t5,a,b,c,d,p,q,V7.cutoff,and_self]
end V7.SL.InitPortable
