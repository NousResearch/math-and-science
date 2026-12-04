import Lemmas.SLInit
namespace V7.SL.Init
def ticks : S → R → ℕ
  | .skip, _ => 0
  | .lit .., _ => 1
  | .set .., _ => 1
  | .seq a b, v => ticks a v + ticks b (a.eval v)
  | .cond i a b, v => 1 + if v i=0 then ticks a v else ticks b v
  | .rep i a, v => 1 + ∑ j ∈ Finset.range (v i), ticks a (a.eval^[j] v)
lemma ticksCompile (p : InitPortable.Code) (v:R) : ticks (p.compile Ctrl.initTarget) v=InitPortable.ticks p v := by
  induction p generalizing v with
  | lit d n => rfl
  | set o d x y => rfl
  | seq a b ha hb => change _ + _ = _ + _; rw [ha,hb,InitPortable.compiledEval _ _ Ctrl.initTargetLaws]
  | cond i a b ha hb => change 1 + (if v i=0 then _ else _) = 1 + (if v i=0 then _ else _);simp only [ha,hb]
  | rep i a ha => change 1 + ∑ j ∈ Finset.range (v i), ticks (a.compile Ctrl.initTarget) ((a.compile Ctrl.initTarget).eval^[j] v) = _;rw [InitPortable.compiledEval _ _ Ctrl.initTargetLaws];simp only [ha,InitPortable.ticks]
theorem ticksExact (D : ℕ) (v:R) : ticks (initProg D) v = 23+6*((v 0).size+((v 0).size*(v 0).size.size).size) := (ticksCompile _ _).trans (InitPortable.ticksExact D v)
theorem ticksBound (D : ℕ) (v:R) : ticks (initProg D) v ≤ 23*((v 0).size+1) := (ticksCompile _ _).le.trans (InitPortable.ticksBound D v)
end V7.SL.Init
