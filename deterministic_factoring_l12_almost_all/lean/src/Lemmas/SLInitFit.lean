import Lemmas.SLInit
import Lemmas.SLInitTrace
namespace V7.SL.Init
def writesFit (W : ℕ) : S → R → Prop
  | .skip, _ => True
  | .lit _ c, _ => c.size≤W
  | .set o _ x y,v => (o.val (v x) (v y)).size≤W
  | .seq a b,v => writesFit W a v ∧ writesFit W b (a.eval v)
  | .cond i a b,v => if v i=0 then writesFit W a v else writesFit W b v
  | .rep i a,v => ∀ j<v i, writesFit W a (a.eval^[j] v)
lemma fitCompile (p : InitPortable.Code) (v:R) (W:ℕ) : writesFit W (p.compile Ctrl.initTarget) v ↔ InitPortable.writesFit W p v := by
  induction p generalizing v with
  | lit d n => rfl
  | set o d x y => cases o <;> rfl
  | seq a b ha hb => change (_ ∧ _) ↔ (_ ∧ _); rw [ha,hb,InitPortable.compiledEval _ _ Ctrl.initTargetLaws]
  | cond i a b ha hb => change (if v i=0 then _ else _) ↔ (if v i=0 then _ else _);simp only [ha,hb]
  | rep i a ha => change (∀ j<v i, _) ↔ (∀ j<v i, _);rw [InitPortable.compiledEval _ _ Ctrl.initTargetLaws];simp only [ha]
abbrev width := InitPortable.width
theorem initWidth (D:ℕ) (v:R) : writesFit (width D (v 0)) (initProg D) v := (fitCompile _ _ _).2 (InitPortable.initWidth D v)
end V7.SL.Init
