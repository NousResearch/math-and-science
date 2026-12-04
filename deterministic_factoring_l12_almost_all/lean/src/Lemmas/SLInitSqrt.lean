import Lemmas.SLInitControl
namespace V7.SL.Init
abbrev S := Ctrl.Stmt 96
abbrev R := Ctrl.Vec 96
/-- Integer sqrt for the control DSL, writing 81 from 80, modifying only 81..86. -/
def sqrtProg : S := InitPortable.sqrtProg.compile Ctrl.initTarget
def prep : S := InitPortable.prep.compile Ctrl.initTarget
def step : S := InitPortable.step.compile Ctrl.initTarget
abbrev mid := InitPortable.mid
@[simp] theorem evalStep : step.eval = InitPortable.step.eval := InitPortable.compiledEval _ _ Ctrl.initTargetLaws _
@[simp] theorem evalPrep : prep.eval = InitPortable.prep.eval := InitPortable.compiledEval _ _ Ctrl.initTargetLaws _
@[simp] theorem evalSqrt : sqrtProg.eval = InitPortable.sqrtProg.eval := InitPortable.compiledEval _ _ Ctrl.initTargetLaws _
theorem sqrtCorrect (v:R) : sqrtProg.eval v 81 = (v 80).sqrt := by rw [evalSqrt]; exact InitPortable.sqrtCorrect v
theorem sqrtFrame (v:R) (i:Fin 96) (hi : i.val < 81 ∨ 86 < i.val) : sqrtProg.eval v i=v i := by rw [evalSqrt]; exact InitPortable.sqrtFrame v i hi
end V7.SL.Init
