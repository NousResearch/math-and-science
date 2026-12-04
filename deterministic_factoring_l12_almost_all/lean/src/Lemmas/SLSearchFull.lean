import Lemmas.SLSearchLift
import Lemmas.SLInitPortableCode
namespace V7.SL.Ctrl
namespace IP
open InitPortable
def convert : IOp → Op
  | .copy => .copy | .add => .add | .div => .div | .mul => .mul | .sub => .sub | .len => .len | .pow2 => .pow2
def target : Target Prog := ⟨Stmt.lit,fun o => Stmt.set (convert o),Stmt.seq,Stmt.cond,Stmt.rep⟩
theorem laws : target.Laws Stmt.eval := by
  constructor
  · intros; rfl
  · intro o d x y v; cases o <;> rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
end IP
/-- Single initialized search program with a framed low-bank trial. -/
def full (D : ℕ) (trial : Stmt 64) : Prog := .seq ((InitPortable.initProg D).compile IP.target) (searchProg (liftTrial trial))
theorem fullCorrect (D : ℕ) (v : Mem) (trial : Stmt 64) (hN : 1 < v 0) (ok : ∀ t : Vec 64, t 0 = v 0 → trial.eval t 7 = GuardNat.run (v 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) : (full D trial).eval v 0 = V7.search D (v 0) := by
  let w := (InitPortable.initProg D).eval v
  obtain ⟨a,b,c,d,e⟩ := InitPortable.initCorrect D v
  change w 0 = v 0 at a
  have tr : TrialOK (w 0) (liftTrial trial) (GuardNat.run (w 0)) := by rw [a];exact liftOK _ _ _ ok
  have eq := searchCorrect D w (liftTrial trial) tr (by omega) (by simpa only [a] using b) (by simpa only [a] using c) (by simpa only [a] using d) (by simpa only [show w 2 = (v 0).size from c] using e)
  rw [a] at eq
  simpa only [full,seqAt, InitPortable.compiledEval IP.target Stmt.eval IP.laws] using eq
end V7.SL.Ctrl
