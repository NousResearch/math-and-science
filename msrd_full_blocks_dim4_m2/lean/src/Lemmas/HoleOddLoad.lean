import Lemmas.HolePencilArithmetic
import Lemmas.HoleOddChords
open Finset
open scoped Classical

theorem srHoleOddLoad {F K : Type} [Field F] [Fintype F] (hq : 5 < Fintype.card F) (he : ¬Even (Fintype.card F)) (a b : Fˣ → K) (r : Fˣ) (x y : Fˣ → F) (hx : ∀ i j, x i=x j ↔ a i=a j) (hy : ∀ i j, y i=y j ↔ b i=b j) (f : Fˣ → F) (hf : ∀ u : Fˣ, f u=x (r*u^2)*(u:F)+y (r*u^2)) (conic : ∃ A B C : F, (∀ u : Fˣ, f u=A*(u:F)^2+B*(u:F)+C) ∨ (∀ u : Fˣ, f u=A*(u:F)+B+C/(u:F))) : (Fintype.card F-1)*(Fintype.card F-3) ≤ 4*SRload a b := by
  classical
  obtain ⟨A,B,C,h⟩ := conic
  let R := fun u : Fˣ => r*u^2
  let S := univ.image R
  have hs : Fintype.card Fˣ ≤ 2*S.card := srHoleSquareImage r
  have hu := Fintype.card_eq_card_units_add_one F
  apply srHoleOddSize hq (s:=S.card) (by omega)
  apply srHolePencilCounts
  intro i hi j hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  rcases srHoleOddChords he r x y hf A B C h with p | p
  · exact Or.inl ((hx _ _).mp ((p u).trans (p v).symm))
  · exact Or.inr ((hy _ _).mp ((p u).trans (p v).symm))
