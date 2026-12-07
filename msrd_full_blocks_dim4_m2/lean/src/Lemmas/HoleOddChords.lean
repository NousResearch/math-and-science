import Lemmas.EvenArcCompletion
import Lemmas.HolePencilCounts
open Finset

theorem srHoleOddChords {F : Type} [Field F] [Fintype F] {f : Fˣ → F} (he : ¬Even (Fintype.card F)) (r : Fˣ) (x y : Fˣ → F) (hf : ∀ u : Fˣ, f u=x (r*u^2)*(u:F)+y (r*u^2)) (A B C : F) (h : (∀ u : Fˣ, f u = A*(u:F)^2+B*(u:F)+C) ∨ (∀ u : Fˣ, f u=A*(u:F)+B+C/(u:F))) : (∀ u : Fˣ, x (r*u^2)=B) ∨ (∀ u : Fˣ, y (r*u^2)=B) := by
  have h2 : (2:F)≠0 := by
    intro h; apply he; apply Nat.even_iff.mpr; apply FiniteField.even_card_iff_char_two.mp
    exact CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using h)
  rcases h with h | h
  · left; intro u
    have p := (hf u).symm.trans (h u)
    have n := (hf (-u)).symm.trans (h (-u)); simp only [neg_sq,Units.val_neg] at n
    have H : (x (r*u^2)-B)*(2*(u:F))=0 := by linear_combination p-n
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (mul_ne_zero h2 u.ne_zero))
  · right; intro u
    have p := (hf u).symm.trans (h u)
    have n := (hf (-u)).symm.trans (h (-u)); simp only [neg_sq,Units.val_neg,div_neg] at n
    have H : (y (r*u^2)-B)*2=0 := by linear_combination p+n
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right h2)

theorem srHoleSquareImage {F : Type} [Field F] [Fintype F] [DecidableEq F] (r : Fˣ) : Fintype.card Fˣ ≤ 2*(univ.image (fun u : Fˣ => r*u^2)).card := by
  change (univ : Finset Fˣ).card ≤ _
  apply card_le_mul_card_image univ 2
  rintro i hi; obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  apply le_trans (card_le_card (t:={u,-u}) ?_) card_le_two
  intro v hv; simp only [mem_filter,mem_univ,true_and] at hv
  simpa only [mem_insert,mem_singleton] using Units.sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel hv)
