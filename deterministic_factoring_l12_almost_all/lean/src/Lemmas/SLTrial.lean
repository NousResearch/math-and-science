import Lemmas.SLTrialPreCheck
namespace V7.SL.Trial
open GuardNat
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
def start : Cmd := block [mm 24 5 5,mm 24 3 24,mm 25 3 5,mm 25 25 6,mm 20 6 6,mm 20 3 20,mm 30 24 24,ms 20 20 30,mm 30 4 24,ms 20 20 30,.set .copy 14 24 24,.lit 40 2,mm 15 40 25,.set .copy 16 20 20,mm 30 4 4,.lit 40 4,mm 31 40 20,ms 17 30 31,.lit 48 0,.lit 8 3,.lit 40 2,.set .sub 9 1 40]
def preCode : Cmd := checkList [14,15,16,17]
def trialCode : Cmd := block [start,preCode,.rep 9 rowTick,.cond 48 (.lit 7 0) (.set .copy 7 49 49)]
private theorem collapse (p:Point) (N:ℕ) (ds:List ℕ) (f:Point → EP) : ((Except.ok p >>= checks N ds) >>= f) = (forPre N ds >>= fun _ => f p) := by unfold checks;cases forPre N ds <;> rfl
theorem trialRuns (v:Mem) : trialCode.eval v 7 = run (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∧ ∀ i:R,i.val<7 → trialCode.eval v i=v i := by
  constructor
  · let w := start.eval v
    let t := preCode.eval w
    let z := (rowTick.eval^[t 9]) t
    have out : trialCode.eval v 7 = errOutput (pointRead z) := by
      change (if z 48=0 then (Stmt.lit 7 0).eval z else (Stmt.set .copy 7 49 49).eval z) 7 = _
      by_cases h:z 48=0 <;> simp [h,pointRead,errOutput,Stmt.eval,Function.update,Op.val]
    rw [out];dsimp only [z];rw [rowLoop]
    have ht : pointRead t = (pointRead w >>= checks (w 0) ([14,15,16,17].map w)) := checkRuns _ (by decide) w
    rw [ht];dsimp only [t];keepCells
    dsimp only [w];unfold start; simp only [pointRead,Ppt,List.map_cons,List.map_nil];trialCalc
    rw [collapse];rfl
  · intro i hi;apply avoidsFrame;revert i;decide
end V7.SL.Trial
