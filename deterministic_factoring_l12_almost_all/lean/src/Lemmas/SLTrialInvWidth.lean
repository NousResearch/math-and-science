import Lemmas.SLTrialWork
import Lemmas.SLInitWidth
namespace V7.SL.Trial
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open GuardNat
structure SmallReg (N:ℕ) (s:Reg) : Prop where
  a : s.a≤N
  b : s.b≤N
  u : s.u≤N
  v : s.v≤N
lemma smallStep {N:ℕ} (hN:0<N) (s:Reg) (h:SmallReg N s) : SmallReg N (step N s) := by
  unfold step;split
  · exact h
  · exact ⟨h.b,(Nat.mod_le ..).trans h.a,h.v,(Nat.mod_lt _ hN).le⟩
lemma smallIter {N:ℕ} (hN:0<N) (m:ℕ) (s:Reg) (h:SmallReg N s) : SmallReg N (iter N m s) := by induction m generalizing s with | zero => exact h | succ m ih => exact ih _ (smallStep hN _ (smallStep hN _ h))
macro "stepWidths" : tactic => `(tactic| simp +decide only [writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,↓reduceIte,true_and,and_true])
lemma eStepWidth (v:Mem) (N W:ℕ) (hn:v 0=N) (hN:0<N) (hw:2*N.size+3≤W) (h:SmallReg N (eReg v)) : writes W eStep v := by
  have ha : v 50≤N := h.a
  have hb : v 51≤N := h.b
  have hu : v 52≤N := h.u
  have hv : v 53≤N := h.v
  have small {x:ℕ} (hx:x≤N) : x.size≤W := by have := Nat.size_le_size hx;omega
  have prod : (v 50/v 51*v 53).size≤W := by have := Init.size_prod (v 50/v 51) (v 53);have := Nat.size_le_size ((Nat.div_le_self (v 50) (v 51)).trans ha);have := Nat.size_le_size hv;omega
  have sum : (v 52+N).size≤W := by have := Init.size_sum (v 52) N;have := Nat.size_le_size hu;omega
  unfold eStep;change (if v 51=0 then True else _);split
  · trivial
  · stepWidths;rw [hn];repeat' constructor
    all_goals first | exact prod | exact sum | exact small ((Nat.div_le_self ..).trans ha) | exact small ((Nat.mod_lt _ hN).le) | exact small ((Nat.mod_le ..).trans ha) | exact (Nat.size_le_size (Nat.sub_le ..)).trans sum | exact small hb | exact small hv
lemma pairWidth (v:Mem) (N W:ℕ) (hn:v 0=N) (hN:0<N) (hw:2*N.size+3≤W) (h:SmallReg N (eReg v)) : writes W pairCode v := by
  refine ⟨eStepWidth _ _ _ hn hN hw h,eStepWidth _ _ _ ((eStepFrame _ 0 (by decide)).trans hn) hN hw ?_⟩;rw [eStepReg,hn];exact smallStep hN _ h
lemma invInitSmall (v:Mem) (N:ℕ) (hn:v 0=N) (hN:0<N) : SmallReg N (eReg (invInit.eval v)) := by unfold eReg invInit;trialCalc;rw [hn];exact ⟨le_rfl,(Nat.mod_lt _ hN).le,Nat.zero_le _,hN⟩
lemma invTraceSmall (v:Mem) (j N:ℕ) (hn:v 0=N) (hN:0<N) : SmallReg N (eReg ((pairCode.eval^[j]) (invInit.eval v))) := by
  rw [(pairIter ..).1,avoidsFrame invInit (i:=0) (by decide),hn];exact smallIter hN _ _ (invInitSmall v N hn hN)
lemma invOutWidth (v:Mem) (N W:ℕ) (hn:v 0=N) (hN:0<N) (hw:2*N.size+3≤W) (h:SmallReg N (eReg v)) : writes W invOut v := by
  have ha : v 50≤N := h.a
  have hu : v 52≤N := h.u
  have small {x:ℕ} (hx:x≤N) : x.size≤W := by have := Nat.size_le_size hx;omega
  unfold invOut;stepWidths;rw [hn];split <;> (try split) <;> repeat' constructor
  all_goals exact small (by omega)
lemma invWidth (v:Mem) (W:ℕ) (hN:0<v 0) (hw:2*(v 0).size+3≤W) : writes W invCode v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold invInit;stepWidths;repeat' constructor
    all_goals first | exact (Nat.size_le_size (Nat.mod_lt _ hN).le).trans (by omega) | exact (Init.size_self_le _).trans (by omega) | omega
  · intro j _;apply pairWidth _ (v 0) _ _ hN hw (invTraceSmall _ _ _ rfl hN)
    rw [iterKeep pairCode 0 (by decide),avoidsFrame invInit (i:=0) (by decide)]
  · apply invOutWidth _ (v 0) _ ((invLoopRuns v).2 0 (by decide)) hN hw;exact invTraceSmall v _ _ rfl hN
end V7.SL.Trial
