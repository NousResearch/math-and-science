import Lemmas.ArcSkewFrame
import Lemmas.ArcBiquadratic
open Finset
namespace SRSegre
variable {F : Type} [Field F]
def frame (f : Fˣ → F) : Fin 5 → Fˣ → F := ![fun _ => 1, fun x => (x:F), fun x => (x:F)^2, f, fun x => (x:F)*f x]
theorem indepLaurent [Fintype F] [DecidableEq F] (h2 : (2:F) ≠ 0) (f : Fˣ → F) (h : Arc f) (hind : LinearIndependent F (frame f)) : ∃ a b c d : F, ∀ i : Fˣ, (i:F)*f i = a*(i:F)^3+b*(i:F)^2+c*(i:F)+d := by
  obtain ⟨g,k,hh⟩ := biquadratic f h
  let w : Fin 5 → Fˣ → F := ![fun i => (i:F)*(f i)^2-(i:F)*f i*g i+k i*(i:F)^2,fun i => (f i)^2+f i*g i-2*k i*(i:F), k, fun i => (i:F)*g i-2*(i:F)*f i,fun i => -g i]
  have orth (i j : Fˣ) : ∑ r, (frame f r i * w r j + w r i * frame f r j) = 0 := by
    simp [frame,w,Fin.sum_univ_succ]; linear_combination hh i j
  obtain ⟨A,ha,hA⟩ := skewFrame (frame f) w hind orth
  have hd (r : Fin 5) : A r r = 0 := (mul_eq_zero.mp (show (2:F)*A r r = 0 by linear_combination ha r r)).resolve_left h2
  refine ⟨-A 4 2/2,(-A 4 1-A 3 2)/2,(-A 4 0-A 3 1)/2,-A 3 0/2,?_⟩
  intro i
  have h3 := hA 3 i; have h4 := hA 4 i
  simp [frame,w,Fin.sum_univ_succ,hd,ha 3 4] at h3 h4
  field_simp [h2]
  linear_combination -(i:F)*h4-h3
end SRSegre
