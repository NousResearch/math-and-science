import Lemmas.ArcTangentIdentity
open Finset
namespace SRSegre
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : Fˣ → F)
lemma biquadratic (h : Arc f) : ∃ g k : Fˣ → F, ∀ i j : Fˣ, ((i:F)+j)*(f j-f i)^2-(g i+g j)*(f j-f i)*((j:F)-i)+(k i+k j)*((j:F)-i)^2 = 0 := by
  choose a b hab he using (fun i => card_eq_two.mp (holes_card f h i))
  refine ⟨fun i => (i:F)*(a i+b i), fun i => (i:F)*(a i*b i), ?_⟩
  intro i j
  by_cases hij : i=j
  · subst j; ring
  have tw := weighted f h i j hij
  have sm := slope_mul f i j (Ne.symm hij)
  simp only [tangent,he,prod_insert (by simpa using hab i : a i ∉ {b i}),prod_insert (by simpa using hab j : a j ∉ {b j}),prod_singleton] at tw
  rw [← sm]
  linear_combination ((j:F)-i)^2 * tw
end SRSegre
