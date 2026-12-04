import Lemmas.SLTrialBody
namespace V7.SL.Trial
open GuardNat
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def checkF (N x:ℕ) (p:Point) : EP := inverse N x >>= fun _ => .ok p
def forPre (N:ℕ) (xs:List ℕ) : Except ℕ PUnit := forIn xs PUnit.unit fun d _ => do let _ ← inverse N d;pure (.yield PUnit.unit)
def checks (N:ℕ) (xs:List ℕ) (p:Point) : EP := forPre N xs >>= fun _ => .ok p
theorem checksCons (N d:ℕ) (xs:List ℕ) (p:Point) : checks N (d::xs) p = (checkF N d p >>= checks N xs) := by
  unfold checks forPre checkF;simp only [List.forIn_cons,bind_assoc,pure_bind];cases h:inverse N d <;> rfl
theorem checksNil (N:ℕ) (p:Point) : checks N [] p=.ok p := rfl
def checkOne (i:R) : Cmd := .cond 48 (.seq (.set .copy 47 i i) invCode) .skip
def checkList (is:List R) : Cmd := block (is.map checkOne)
theorem oneRuns (v:Mem) (i:R) : pointRead ((checkOne i).eval v) = (pointRead v >>= checkF (v 0) (v i)) := by
  let w := (Stmt.set .copy 47 i i).eval v
  have t := (invRuns w).1
  have hn : w 0=v 0 := by dsimp only [w];trialCalc
  have hx : w 47=v i := by dsimp only [w];trialCalc
  rw [hn,hx] at t
  by_cases h:v 48=0
  · change pointRead (if v 48=0 then invCode.eval w else v) = _
    rw [ite_eq_left h];simp only [pointRead,ite_eq_left h]
    have hp : Ppt (invCode.eval w) = Ppt v := by unfold Ppt;rw [(invRuns w).2 24 (by decide),(invRuns w).2 25 (by decide)];dsimp only [w];trialCalc
    rw [hp];change _ = (inverse (v 0) (v i) >>= _);rw [←t];unfold invRead;split <;> rfl
  · simp [checkOne,Stmt.eval,h,pointRead,Bind.bind,Except.bind]
theorem checkRuns (is:List R) (lo:∀ i ∈ is,i.val<47) (v:Mem) : pointRead ((checkList is).eval v) = (pointRead v >>= checks (v 0) (is.map v)) := by
  induction is generalizing v with
  | nil => change pointRead v = _;cases pointRead v <;> rfl
  | cons i is ih =>
    let w := (checkOne i).eval v
    have fw (j:R) (hj:j.val<47) : w j=v j := by
      change (if v 48=0 then invCode.eval ((Stmt.set .copy 47 i i).eval v) else v) j = _
      split
      · rw [(invRuns _).2 j (by omega)];have ne:j≠47 := by frameNe
        simp [Stmt.eval,Function.update,ne]
      · rfl
    change pointRead ((checkList is).eval w) = _
    rw [ih (fun j hj => lo j (by simp [hj])) w,fw 0 (by decide)]
    have hm : is.map w = is.map v := List.map_congr_left (fun j hj => fw j (lo j (by simp [hj])))
    rw [hm,show pointRead w=_ from oneRuns v i,bind_assoc];simp only [List.map_cons];congr 1;funext p;exact (checksCons ..).symm
end V7.SL.Trial
