import Lemmas.ArcTangentIdentity
open Finset
namespace SRSegre
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
lemma tripleProduct (hq : 5 < Fintype.card F) (t : Fˣ) : ∃ i j k : Fˣ, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i*j*k=t := by
  have hcard := Fintype.card_eq_card_units_add_one F
  let S := (univ : Finset Fˣ).filter (fun j => j^2=t)
  have hs : S.card ≤ 2 := by
    by_contra! hbig
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hbig
    have H (x : Fˣ) (hx : x ∈ S) : (x:F)^2=(t:F) := by exact_mod_cast (mem_filter.mp hx).2
    have hj' := (sq_eq_sq_iff_eq_or_eq_neg.mp ((H j hj).trans (H i hi).symm)).resolve_left (fun e => hij (Units.ext e).symm)
    have hk' := (sq_eq_sq_iff_eq_or_eq_neg.mp ((H k hk).trans (H i hi).symm)).resolve_left (fun e => hik (Units.ext e).symm)
    exact hjk (Units.ext (hj'.trans hk'.symm))
  have hsmall : (S ∪ {1,t}).card < (univ : Finset Fˣ).card := by
    have hu := card_union_le S {1,t}; have hp := card_le_two (a := (1:Fˣ)) (b := t); rw [card_univ]; omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hjS : j ∉ S := fun e => hj (mem_union_left _ e)
  have hj1 : j ≠ 1 := fun e => hj (mem_union_right _ (mem_insert.mpr (Or.inl e)))
  have hjt : j ≠ t := fun e => hj (mem_union_right _ (mem_insert.mpr (Or.inr (mem_singleton.mpr e))))
  refine ⟨1,j,t/j,Ne.symm hj1,?_,?_,by rw [one_mul,mul_comm,div_mul_cancel]⟩
  · intro he; apply hjS; exact mem_filter.mpr ⟨mem_univ _, by simpa [pow_two] using (eq_div_iff_mul_eq'.mp he)⟩
  · intro he; apply hjt; simpa using (eq_div_iff_mul_eq'.mp he)
lemma laurentCases (hq : 5 < Fintype.card F) (f : Fˣ → F) (h : Arc f) (a b c d : F) (hh : ∀ i : Fˣ, (i:F)*f i = a*(i:F)^3+b*(i:F)^2+c*(i:F)+d) : a = 0 ∨ d = 0 := by
  by_contra! hn
  let t := Units.mk0 (-d/a) (div_ne_zero (neg_ne_zero.mpr hn.2) hn.1)
  obtain ⟨i,j,k,hij,hjk,hik,he⟩ := tripleProduct hq t
  have ht : (i:F)*(j:F)*(k:F) = -d/a := congrArg Units.val he
  have hd := (eq_div_iff hn.1).mp ht
  apply h i j k hij hjk hik
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero i.ne_zero j.ne_zero) k.ne_zero)
  linear_combination ((j:F)-(i:F))*((k:F)-(i:F))*((j:F)-(k:F))*hd + ((k:F)-(i:F))*(i:F)*(k:F)*hh j - ((j:F)-(i:F))*(i:F)*(j:F)*hh k + ((j:F)-(k:F))*(j:F)*(k:F)*hh i
end SRSegre
