import Lemmas.HoleEvenLoad
import Lemmas.HoleOddLoad
open scoped Classical

theorem srHoleParityLoad {F K : Type} [Field F] [Fintype F] (hq : 5 < Fintype.card F) (a b : Fˣ → K) (r : Fˣ) (x y : Fˣ → F) (hx : ∀ i j, x i=x j ↔ a i=a j) (hy : ∀ i j, y i=y j ↔ b i=b j) (H : let R := fun u : Fˣ => r*u^2; let f := fun u : Fˣ => x (R u)*(u:F)+y (R u); SRarc f ∧ ∀ i u, f u=x i*(u:F)+y i ↔ R u=i) (oddArc : Odd (Fintype.card F) → ∀ f : Fˣ → F, SRarc f → ∃ A B C : F, (∀ u : Fˣ, f u=A*(u:F)^2+B*(u:F)+C) ∨ (∀ u : Fˣ, f u=A*(u:F)+B+C/(u:F))) : if Even (Fintype.card F) then (Fintype.card F-2)^2 ≤ 2*SRload a b else (Fintype.card F-1)*(Fintype.card F-3) ≤ 4*SRload a b := by
  let f (u : Fˣ) := x (r*u^2)*(u:F)+y (r*u^2)
  split_ifs with he
  · exact srHoleEvenLoad hq he a b r x y hx hy f H.1 H.2
  · exact srHoleOddLoad hq he a b r x y hx hy f (fun _ => rfl) (oddArc (Nat.not_even_iff_odd.mp he) f H.1)
