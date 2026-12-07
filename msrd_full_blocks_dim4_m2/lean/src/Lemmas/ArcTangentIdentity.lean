import Lemmas.ArcTangentProducts
open Finset
namespace SRSegre
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : Fˣ → F)
private abbrev E (i : Fˣ) := (univ : Finset Fˣ).erase i
noncomputable def holes (i : Fˣ) := ((E i).image (slope f i))ᶜ
abbrev Arc (f : Fˣ → F) := ∀ i j k : Fˣ, i ≠ j → j ≠ k → i ≠ k → (f j-f i)*((k:F)-(i:F)) ≠ (f k-f i)*((j:F)-(i:F))
private lemma inj (h : Arc f) (i : Fˣ) : Set.InjOn (slope f i) ↑(E i) := by
  intro j hj k hk he; have hj' := (mem_erase.mp hj).1; have hk' := (mem_erase.mp hk).1
  by_contra ne; exact h i j k hj'.symm ne hk'.symm ((div_eq_div_iff (diff hj') (diff hk')).mp he)
lemma holes_card (h : Arc f) (i : Fˣ) : (holes f i).card = 2 := by
  rw [holes,card_compl,card_image_of_injOn (inj f h i),E,card_erase_of_mem (mem_univ _),card_univ]
  have := Fintype.card_eq_card_units_add_one F; have := Fintype.card_pos (α := Fˣ); omega
omit [Fintype F] [DecidableEq F] in
lemma slope_mul (i j : Fˣ) (h : j ≠ i) : slope f i j * ((j:F)-i) = f j-f i := div_mul_cancel₀ _ (diff h)
noncomputable def tangent (i : Fˣ) (z : F) := ∏ t ∈ holes f i, (t-z)
lemma weighted (h : Arc f) (i j : Fˣ) (hij : i ≠ j) : (i:F) * tangent f i (slope f i j) = -(j:F) * tangent f j (slope f i j) := by
  let z := slope f i j
  let s := (E i).erase j
  let P (a : Fˣ) := ∏ k ∈ s, ((k:F)-a)
  let M (a : Fˣ) := ∏ k ∈ s, (slope f a k-z)
  have he : (E j).erase i = s := erase_right_comm
  have hj : j ∈ E i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hi : i ∈ E j := mem_erase.mpr ⟨hij,mem_univ _⟩
  have hx := ordinate i; have hy := ordinate j
  rw [← mul_prod_erase _ (fun k : Fˣ => (k:F)-i) hj] at hx
  rw [← mul_prod_erase _ (fun k : Fˣ => (k:F)-j) hi, he] at hy
  have hp : (i:F)*P i = -(j:F)*P j := by
    apply mul_right_cancel₀ (diff hij.symm); dsimp only [P]; linear_combination hy-hx
  have hc : M i * P i = M j * P j := by
    dsimp only [M,P]; rw [← prod_mul_distrib, ← prod_mul_distrib]; apply prod_congr rfl
    intro k hk; have hk' := mem_erase.mp hk; have hki := (mem_erase.mp hk'.2).1; have hkj := hk'.1
    dsimp only [z]; linear_combination slope_mul f i k hki - slope_mul f j k hkj - slope_mul f i j hij.symm
  have pj : P j ≠ 0 := prod_ne_zero_iff.mpr (fun k hk => diff (mem_erase.mp hk).1)
  have hm : (i:F)*M j = -(j:F)*M i := by
    apply mul_right_cancel₀ pj; linear_combination (M i)*hp-(i:F)*hc
  have hxi := part (E i) (slope f i) (inj f h i) hj
  have hyj := part (E j) (slope f j) (inj f h j) hi
  rw [common] at hxi
  rw [swap f i j,he,common] at hyj
  change tangent f i z * M i = _ at hxi
  change tangent f j z * M j = _ at hyj
  have hn : M i ≠ 0 := by
    intro e; rw [e,mul_zero] at hxi; exact (prod_ne_zero_iff.mpr (fun (u : Fˣ) _ => u.ne_zero)) hxi.symm
  apply mul_right_cancel₀ hn
  change _ * tangent f i z * M i = _ * tangent f j z * M i
  linear_combination (i:F)*(hxi-hyj) + (tangent f j z)*hm
end SRSegre
