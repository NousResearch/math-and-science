import Lemmas.SLInitSqrt
namespace V7.SL.Init
abbrev initProg := Ctrl.initCode
theorem initCorrect (D : ℕ) (v:R) : let w := (initProg D).eval v; w 0 = v 0 ∧ w 1 = V7.cutoff D (v 0) ∧ w 2 = (v 0).size ∧ w 64 = (v 0).sqrt ∧ w 65 = (v 0).size^6 := Ctrl.initializeCorrect D v
theorem initFrame (D : ℕ) (v:R) (i:Fin 96) (h1 : i≠1) (h2:i≠2) (h64:i≠64) (h65:i≠65) (hi : i.val < 80 ∨ 87 < i.val) : (initProg D).eval v i=v i := by
  change Ctrl.Stmt.eval ((InitPortable.initProg D).compile Ctrl.initTarget) v i=v i
  rw [InitPortable.compiledEval _ _ Ctrl.initTargetLaws]
  have h80 : i≠80 := by intro e;subst i;norm_num at hi
  have h87 : i≠87 := by intro e;subst i;norm_num at hi
  have hs : i.val < 81 ∨ 86 < i.val := by omega
  have hp (w:R) : InitPortable.preCode.eval w i=w i := by port_asm
  have ha (w:R) : InitPortable.argCode.eval w i=w i := by port_asm
  have hc (w:R) : (InitPortable.cutCode D).eval w i=w i := by port_asm
  have hh (w:R) : InitPortable.hCode.eval w i=w i := by port_asm
  simp only [InitPortable.initProg,InitPortable.eSeq,hp,ha,hc,hh]
end V7.SL.Init
