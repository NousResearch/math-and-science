import Lemmas.SLTrialScalar
namespace V7.SL.Trial
open GuardNat
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
abbrev EP := Except ℕ Point
def scalF (N a b r:ℕ) (p:Point) : EP := r.bits.reverse.tail.foldlM (curve N a b p) p
def forScal (N a b r:ℕ) (xs:List ℕ) (p:Point) : EP := forIn xs p fun _ p => do return .yield (← scalF N a b r p)
def rowF (N a b n r:ℕ) (p:Point) : EP := if r%2=1 then forScal N a b r (List.range n) p else .ok p
theorem bodyCons (N a b n r:ℕ) (rs:List ℕ) (p:Point) : body N a b n (r::rs) p = (rowF N a b n r p >>= body N a b n rs) := by
  unfold body rowF forScal scalF;by_cases h:r%2=1 <;> simp only [h,ite_true,ite_false,List.forIn_cons,bind_pure,bind_assoc,pure_bind];rfl
theorem bodyNil (N a b n:ℕ) (p:Point) : body N a b n [] p = .ok p := rfl
theorem scalCons (N a b r i:ℕ) (xs:List ℕ) (p:Point) : forScal N a b r (i::xs) p = (scalF N a b r p >>= forScal N a b r xs) := by unfold forScal;simp only [List.forIn_cons,bind_assoc,pure_bind]
theorem scalarLoop (xs:List ℕ) (v:Mem) : pointRead ((scalar.eval^[xs.length]) v) = (pointRead v >>= forScal (v 0) (v 4) (v 20) (v 8) xs) := by
  induction xs generalizing v with
  | nil => change pointRead v = _;cases pointRead v <;> rfl
  | cons i xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,ih,scalarRuns];keepCells
    rw [bind_assoc];congr 1;funext p;exact (scalCons ..).symm
def rowPrep : Cmd := block [.lit 40 2,.set .mod 12 8 40,.set .add 11 2 40]
def rowCode : Cmd := .seq rowPrep (.cond 12 .skip (.rep 11 scalar))
def rowTick : Cmd := .seq rowCode (block [.lit 40 1,.set .add 8 8 40])
theorem rowRuns (v:Mem) : pointRead (rowCode.eval v) = (pointRead v >>= rowF (v 0) (v 4) (v 20) (v 2+2) (v 8)) := by
  let w := rowPrep.eval v
  have hw (i:R) (h:avoids i rowPrep=true) : w i=v i := avoidsFrame _ h _
  have t : w 12=v 8%2 := by dsimp only [w];unfold rowPrep;trialCalc
  have c : w 11=v 2+2 := by dsimp only [w];unfold rowPrep;trialCalc
  change pointRead (if w 12=0 then w else (scalar.eval^[w 11]) w) = _
  rw [t,c];by_cases e:v 8%2=0
  · have ne : v 8%2≠1 := by omega
    rw [ite_eq_left e];simp (disch := decide) only [pointRead,Ppt,hw];split <;> simp [Bind.bind,Except.bind,rowF,ne]
  · have eq : v 8%2=1 := by omega
    rw [ite_eq_right e];have s := scalarLoop (List.range (v 2+2)) w;rw [List.length_range] at s;rw [s]
    simp (disch := decide) only [pointRead,Ppt,hw];split <;> simp [Bind.bind,Except.bind,rowF,eq]
theorem rowCount (v:Mem) : rowTick.eval v 8=v 8+1 := by
  change (block _).eval (rowCode.eval v) 8 = _;trialCalc;keepCells
theorem rowTickRuns (v:Mem) : pointRead (rowTick.eval v)=pointRead (rowCode.eval v) := by unfold rowTick pointRead Ppt;trialCalc
theorem rowLoop (m:ℕ) (v:Mem) : pointRead ((rowTick.eval^[m]) v) = (pointRead v >>= body (v 0) (v 4) (v 20) (v 2+2) (List.range' (v 8) m)) := by
  induction m generalizing v with
  | zero => change pointRead v = _;cases pointRead v <;> rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih,rowTickRuns,rowRuns,rowCount,List.range'_succ,bind_assoc];keepCells
    congr 1;funext p;exact (bodyCons ..).symm
end V7.SL.Trial
