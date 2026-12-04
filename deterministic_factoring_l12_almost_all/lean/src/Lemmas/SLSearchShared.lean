import Lemmas.SLSearchEmit
import Lemmas.SLCore
namespace V7.SL.Ctrl.Shared
def op : Ctrl.Op → V7.SL.Op
  | .copy => .copy | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .len => .len | .pow2 => .pow2
def unop : V7.SL.Op → Ctrl.Op
  | .copy => .copy | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .len => .len | .pow2 => .pow2
def target (k : ℕ) : Ctrl.Target (V7.SL.Stmt k) k := ⟨.skip,.lit,fun o => .set (op o),.seq,.cond,.rep⟩
theorem laws (k : ℕ) : (target k).Laws V7.SL.Stmt.eval := by
  constructor
  · intros; rfl
  · intros; rfl
  · intro o d x y v; cases o <;> rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
def read {k : ℕ} : V7.SL.Stmt k → Ctrl.Stmt k
  | .skip => .skip | .lit d x => .lit d x | .set o d x y => .set (unop o) d x y
  | .seq p q => .seq (read p) (read q) | .cond x p q => .cond x (read p) (read q) | .rep x p => .rep x (read p)
theorem roundtrip {k : ℕ} (p : V7.SL.Stmt k) : Ctrl.emit (target k) (read p) = p := by
  induction p with
  | skip => rfl
  | lit d x => rfl
  | set o d x y => cases o <;> rfl
  | seq p q a b => exact congrArg₂ V7.SL.Stmt.seq a b
  | cond x p q a b => exact congrArg₂ (V7.SL.Stmt.cond x) a b
  | rep x p a => exact congrArg (V7.SL.Stmt.rep x) a
theorem readEval {k : ℕ} (p : V7.SL.Stmt k) : (read p).eval = p.eval := by
  have h := Ctrl.emitCorrect (target k) V7.SL.Stmt.eval (laws k) (read p)
  rw [roundtrip] at h;exact h.symm
def program (D : ℕ) (trial : V7.SL.Stmt 64) : V7.SL.Stmt 96 := Ctrl.emit (target 96) (Ctrl.full D (read trial))
theorem programCorrect (D : ℕ) (v : V7.SL.Vec 96) (p : V7.SL.Stmt 64) (hN : 1 < v 0) (ok : ∀ t : V7.SL.Vec 64, t 0 = v 0 → p.eval t 7 = GuardNat.run (v 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) : (program D p).eval v 0 = V7.search D (v 0) := by
  apply Ctrl.emittedSearch (target 96) V7.SL.Stmt.eval (laws 96) D v (read p) hN
  simpa only [readEval] using ok
end V7.SL.Ctrl.Shared
