import Lemmas.CIIWordPairMoves
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {k q : ℕ}
private def Strip (w : ExteriorWords (k+3) (CiiBare q)) := ∃ b u z, RightGenerator (k+2) (CiiBare q) z ∧ ciiPush b u z = w
private lemma swapHead {T : Type*} (a b : T) (x : Fin k → T) : Fin.cons a (Fin.cons b x) ∘ Equiv.swap (0:Fin (k+2)) 1 = Fin.cons b (Fin.cons a x) := Matrix.cons_cons_comp_swap_zero_one _ _ _
private lemma frontDiag (c : Fin (k+3) → Bool) (x : Fin (k+3) → CiiBare q) (hc : c 0 ≠ c 1) (hx : x 0 = x 1) : Strip (wedgeWord c x) := by
  cases c using Fin.consCases with | cons a c =>
  cases c using Fin.consCases with | cons b c =>
  cases c using Fin.consCases with | cons d c =>
  cases x using Fin.consCases with | cons u x =>
  cases x using Fin.consCases with | cons v x =>
  cases x using Fin.consCases with | cons t x =>
  refine ⟨d,t,_,RightGenerator.diag (Fin.cons a (Fin.cons b c)) (Fin.cons u (Fin.cons v x)) 0 1 rfl ?_ ?_,cii_push_pair _ _ _ _ _ _ _ _⟩
  · exact hc
  · exact hx
private lemma frontBin (c : Fin (k+3) → Bool) (x : Fin (k+3) → CiiBare q) (hc : c 0 ≠ c 1) (hx : x 0 ≠ x 1) : Strip (wedgeWord c x + wedgeWord c (x ∘ Equiv.swap (0:Fin (k+3)) 1)) := by
  cases c using Fin.consCases with | cons a c =>
  cases c using Fin.consCases with | cons b c =>
  cases c using Fin.consCases with | cons d c =>
  cases x using Fin.consCases with | cons u x =>
  cases x using Fin.consCases with | cons u' x =>
  cases x using Fin.consCases with | cons v x =>
  refine ⟨d,v,_,RightGenerator.binom (Fin.cons a (Fin.cons b c)) (Fin.cons u (Fin.cons u' x)) 0 1 rfl hc hx,?_⟩
  simp only [map_add,swapHead,cii_push_pair]
private lemma tailDiag (c : Fin (k+3) → Bool) (x : Fin (k+3) → CiiBare q) (i j : Fin (k+2)) (ha : j.val = i.val+1) (hc : c i.succ ≠ c j.succ) (hx : x i.succ = x j.succ) : Strip (wedgeWord c x) := by
  cases c using Fin.consCases with | cons a c =>
  cases x using Fin.consCases with | cons u x =>
  exact ⟨a,u,_, RightGenerator.diag c x i j ha hc hx, cii_push_word _ _ _ _⟩
private lemma tailBin (c : Fin (k+3) → Bool) (x : Fin (k+3) → CiiBare q) (i j : Fin (k+2)) (ha : j.val = i.val+1) (hc : c i.succ ≠ c j.succ) (hx : x i.succ ≠ x j.succ) : Strip (wedgeWord c x + wedgeWord c (x ∘ Equiv.swap i.succ j.succ)) := by
  cases c using Fin.consCases with | cons a c =>
  cases x using Fin.consCases with | cons u x =>
  refine ⟨a,u,_, RightGenerator.binom c x i j ha hc hx, ?_⟩
  simp only [map_add,cii_push_word,cii_cons_swap_succ]
theorem cii_strip_right {w : ExteriorWords (k+3) (CiiBare q)} (hw : RightGenerator (k+3) _ w) : ∃ b u z, RightGenerator (k+2) _ z ∧ ciiPush b u z = w := by
  change Strip w
  cases hw with
  | diag c x i j ha hc hx =>
    cases i using Fin.cases with
    | zero => have hj : j = 1 := Fin.ext (by simpa using ha); subst j; exact frontDiag c x hc hx
    | succ i => cases j using Fin.cases with
                | zero => simp at ha
                | succ j => exact tailDiag c x i j (by simpa using ha) hc hx
  | binom c x i j ha hc hx =>
    cases i using Fin.cases with
    | zero => have hj : j = 1 := Fin.ext (by simpa using ha); subst j; exact frontBin c x hc hx
    | succ i => cases j using Fin.cases with
                | zero => simp at ha
                | succ j => exact tailBin c x i j (by simpa using ha) hc hx
end CartanClassicalInstantonSymbols
