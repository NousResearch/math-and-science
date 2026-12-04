import Lemmas.SLTrialInverse
namespace V7.SL.Trial
open GuardNat
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def mm (d x y:R) : Cmd := block [.set .mul d x y,.set .mod d d 0]
def ma (d x y:R) : Cmd := block [.set .add d x y,.set .mod d d 0]
def ms (d x y:R) : Cmd := block [.set .mod 46 y 0,.set .add d x 0,.set .sub d d 46,.set .mod d d 0]
def dblCode : Cmd := block [.lit 40 2,.lit 41 3,mm 30 24 24,mm 30 41 30,mm 31 40 4,mm 31 31 24,ma 30 30 31,ma 30 30 20,mm 30 30 49,mm 31 30 30,ms 31 31 4,mm 32 40 24,ms 31 31 32,ms 32 24 31,mm 32 30 32,ms 25 32 25,.set .copy 24 31 31]
def chordCode : Cmd := block [ms 30 22 25,mm 30 30 49,mm 31 30 30,ms 31 31 4,ms 31 31 24,ms 31 31 21,ms 32 24 31,mm 32 30 32,ms 25 32 25,.set .copy 24 31 31]
def Ppt (v:Mem) : Point := (v 24,v 25)
def Qpt (v:Mem) : Point := (v 21,v 22)
macro "trialCalc" : tactic => `(tactic| simp (config := {decide := true}) only [block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,↓reduceIte,mm,ma,ms,dbl,chord,mul,add,sub,Ppt,Qpt])
theorem dblRuns (v:Mem) : Ppt (dblCode.eval v) = dbl (v 0) (v 4) (v 20) (Ppt v) (v 49) := by unfold dblCode;trialCalc
theorem chordRuns (v:Mem) : Ppt (chordCode.eval v) = chord (v 0) (v 4) (Qpt v) (Ppt v) (v 49) := by unfold chordCode;trialCalc
def avoids (i:R) : Cmd → Bool
  | .skip => true | .lit d _ | .set _ d _ _ => decide (i ≠ d)
  | .seq p q | .cond _ p q => avoids i p && avoids i q | .rep _ p => avoids i p
theorem avoidsFrame {i:R} (p:Cmd) (h:avoids i p = true) (v:Mem) : p.eval v i=v i := by
  induction p generalizing v with
  | skip => rfl
  | lit d n => have ne : i≠d := by simpa [avoids] using h
               simp [Stmt.eval,Function.update,ne]
  | set o d x y => have ne : i≠d := by simpa [avoids] using h
                   simp [Stmt.eval,Function.update,ne]
  | seq p q hp hq => obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h; exact (hq b _).trans (hp a _)
  | cond x p q hp hq => obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h; simp only [Stmt.eval];split <;> first | apply hp a | apply hq b
  | rep x p hp =>
    have I (n:ℕ) (w:Mem) : (p.eval^[n]) w i=w i := by
      induction n generalizing w with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply,ih];exact hp h w
    apply I
def pointRead (v:Mem) : Except ℕ Point := if v 48=0 then .ok (Ppt v) else .error (v 49)
def chordArg : Cmd := ms 47 21 24
def dblArg : Cmd := block [.lit 40 2,mm 47 40 25]
def chordInv : Cmd := .seq chordArg invCode
def dblInv : Cmd := .seq dblArg invCode
def chordGuard : Cmd := .seq chordInv (.cond 48 chordCode .skip)
def curveRest : Cmd := .seq dblCode (.cond 23 .skip chordGuard)
def curveCode : Cmd := .seq dblInv (.cond 48 curveRest .skip)
macro "keepCells" : tactic => `(tactic| simp (disch := decide) only [avoidsFrame])
theorem chordInvRuns (v:Mem) : invRead (chordInv.eval v) = inverse (v 0) (sub (v 0) (v 21) (v 24)) := by
  change invRead (invCode.eval _) = _;rw [(invRuns _).1];unfold chordArg;trialCalc
theorem dblInvRuns (v:Mem) : invRead (dblInv.eval v) = inverse (v 0) (mul (v 0) 2 (v 25)) := by
  change invRead (invCode.eval _) = _;rw [(invRuns _).1];unfold dblArg;trialCalc
theorem chordGuardRuns (v:Mem) : pointRead (chordGuard.eval v) = (inverse (v 0) (sub (v 0) (v 21) (v 24)) >>= fun f => .ok (chord (v 0) (v 4) (Qpt v) (Ppt v) f)) := by
  let w := chordInv.eval v
  have h := chordInvRuns v
  change invRead w = _ at h
  rw [←h];unfold invRead
  change pointRead (if w 48=0 then chordCode.eval w else w) = _
  by_cases a : w 48=0
  · simp only [a,ite_true];change pointRead (chordCode.eval w) = .ok _
    unfold pointRead;rw [avoidsFrame chordCode (i:=48) (by decide),ite_eq_left a,chordRuns]
    dsimp only [w,Qpt,Ppt];keepCells
  · simp only [ite_eq_right a,pointRead];rfl
theorem curveRestRuns (w:Mem) (h:w 48=0) : pointRead (curveRest.eval w) = (let p := dbl (w 0) (w 4) (w 20) (Ppt w) (w 49); if w 23=0 then .ok p else inverse (w 0) (sub (w 0) (Qpt w).1 p.1) >>= fun f => .ok (chord (w 0) (w 4) (Qpt w) p f)) := by
  let t := dblCode.eval w
  have f (i:R) (hi:avoids i dblCode=true) : t i = w i := avoidsFrame _ hi _
  have P : Ppt t = _ := dblRuns w
  change pointRead (if t 23=0 then t else chordGuard.eval t) = _
  rw [f 23 (by decide)];by_cases b:w 23=0
  · simp only [b,ite_true,pointRead,f 48 (by decide),h,P]
  · simp only [b,ite_false,chordGuardRuns]
    have px := congrArg Prod.fst P
    change t 24 = _ at px
    simp (disch := decide) only [px,P,Qpt,f]
theorem curveRuns (v:Mem) : pointRead (curveCode.eval v) = curve (v 0) (v 4) (v 20) (Qpt v) (Ppt v) (decide (v 23 ≠ 0)) := by
  let w := dblInv.eval v
  have h := dblInvRuns v;change invRead w = _ at h
  unfold curve;change pointRead (if w 48=0 then curveRest.eval w else w) = (inverse (v 0) (mul (v 0) 2 (v 25)) >>= _)
  rw [←h];unfold invRead;by_cases a : w 48=0
  · simp only [a,ite_true];rw [curveRestRuns _ a];dsimp only [w,Qpt,Ppt];keepCells
    by_cases b:v 23=0 <;> simp [b,Bind.bind,Except.bind] <;> rfl
  · simp [a,pointRead,Bind.bind,Except.bind]
end V7.SL.Trial
