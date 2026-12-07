import Lemmas.ArcDependentForms
import Lemmas.ArcLaurentCases

def SRarc {F : Type} [Field F] (f : Fˣ → F) : Prop := ∀ i j k : Fˣ, i ≠ j → j ≠ k → i ≠ k → (f j-f i)*((k:F)-(i:F)) ≠ (f k-f i)*((j:F)-(i:F))

theorem srOddArc {F : Type} [Field F] [Fintype F] (hq : 5 < Fintype.card F) (ho : Odd (Fintype.card F)) (f : Fˣ → F) (h : SRarc f) : ∃ A B C : F, (∀ u : Fˣ, f u = A*(u:F)^2+B*(u:F)+C) ∨ (∀ u : Fˣ, f u = A*(u:F)+B+C/(u:F)) := by
  classical
  by_cases hind : LinearIndependent F (SRSegre.frame f)
  · have h2 : (2:F) ≠ 0 := by
      intro e
      have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using e)
      have he := FiniteField.even_card_iff_char_two.mp (ringChar.eq F 2)
      obtain ⟨n,hn⟩ := ho; omega
    obtain ⟨a,b,c,d,hh⟩ := SRSegre.indepLaurent h2 f h hind
    rcases SRSegre.laurentCases hq f h a b c d hh with rfl | rfl
    · refine ⟨b,c,d,Or.inr ?_⟩; intro i; field_simp [i.ne_zero]; linear_combination hh i
    · refine ⟨a,b,c,Or.inl ?_⟩; intro i; apply mul_left_cancel₀ i.ne_zero; linear_combination hh i
  · exact SRSegre.depForms hq f h hind
