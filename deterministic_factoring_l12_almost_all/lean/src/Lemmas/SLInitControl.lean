import Lemmas.SLSearchSyntax
import Lemmas.SLInitPortableFit
namespace V7.SL.Ctrl
private def initOp : InitPortable.IOp → Op
  | .copy => .copy | .add => .add | .div => .div | .mul => .mul | .sub => .sub | .len => .len | .pow2 => .pow2
def initTarget : InitPortable.Target (Stmt 96) := ⟨.lit,fun o => .set (initOp o),.seq,.cond,.rep⟩
lemma initTargetLaws : initTarget.Laws Stmt.eval := by
  constructor
  · intros; rfl
  · intro o;cases o <;> intros <;> rfl
  · intros;rfl
  · intros;rfl
  · intros;rfl
/-- Concrete initializer for the very same syntax as the outer controller. -/
def initCode (D:ℕ) : Stmt 96 := (InitPortable.initProg D).compile initTarget
theorem initializeCorrect (D:ℕ) (v:Vec 96) : let w := (initCode D).eval v; w 0=v 0 ∧ w 1=V7.cutoff D (v 0) ∧ w 2=(v 0).size ∧ w 64=(v 0).sqrt ∧ w 65=(v 0).size^6 := by
  unfold initCode
  rw [InitPortable.compiledEval _ _ initTargetLaws]
  exact InitPortable.initCorrect D v
end V7.SL.Ctrl
