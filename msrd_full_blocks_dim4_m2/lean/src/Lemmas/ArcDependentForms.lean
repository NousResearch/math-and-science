import Lemmas.ArcLaurent
open Finset
namespace SRSegre
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Forms (f : Fˣ → F) := ∃ A B C : F, (∀ u : Fˣ, f u = A*(u:F)^2+B*(u:F)+C) ∨ (∀ u : Fˣ, f u = A*(u:F)+B+C/(u:F))
private lemma polyInj {a b c : F} {i j k : Fˣ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : ∀ u : Fˣ, a+b*(u:F)+c*(u:F)^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  have p (x y : Fˣ) (hn : x ≠ y) : b+c*((x:F)+y)=0 := by
    apply mul_right_cancel₀ (diff hn); linear_combination h x-h y
  have hc : c=0 := by apply mul_right_cancel₀ (diff hij); linear_combination p i k hik-p j k hjk
  have hb : b=0 := by simpa [hc] using p i j hij
  exact ⟨by simpa [hb,hc] using h i,hb,hc⟩
lemma depForms (hq : 5 < Fintype.card F) (f : Fˣ → F) (h : Arc f) (hn : ¬ LinearIndependent F (frame f)) : Forms f := by
  rw [Fintype.linearIndependent_iff] at hn
  push_neg at hn
  obtain ⟨a,hs,r,hr⟩ := hn
  have he (u : Fˣ) : a 0+a 1*(u:F)+a 2*(u:F)^2+a 3*f u+a 4*(u:F)*f u=0 := by
    have := congrFun hs u; simpa [Finset.sum_apply,Fin.sum_univ_succ,frame,mul_assoc,add_assoc] using this
  have hu := Fintype.card_eq_card_units_add_one F
  by_cases h4 : a 4=0
  · by_cases h3 : a 3=0
    · obtain ⟨i,_,j,_,k,_,hij,hik,hjk⟩ := two_lt_card.mp (show 2 < (univ : Finset Fˣ).card by rw [card_univ]; omega)
      obtain ⟨h0,h1,h2⟩ := polyInj hij hjk hik (fun u => by simpa only [h3,h4,zero_mul,add_zero] using he u)
      exfalso; apply hr; fin_cases r <;> assumption
    · refine ⟨-a 2/a 3,-a 1/a 3,-a 0/a 3,Or.inl ?_⟩; intro i; field_simp [h3]; linear_combination he i - (i:F)*f i*h4
  · by_cases h3 : a 3=0
    · refine ⟨-a 2/a 4,-a 1/a 4,-a 0/a 4,Or.inr ?_⟩; intro i; field_simp [h4,i.ne_zero]; linear_combination he i - f i*h3
    · let t := Units.mk0 (-a 3/a 4) (div_ne_zero (neg_ne_zero.mpr h3) h4)
      have ht : a 4*(t:F) = -a 3 := by dsimp [t]; field_simp
      have H (u : Fˣ) : (a 4*f u+a 1+a 2*((u:F)+t))*((u:F)-t)=0 := by
        linear_combination he u-he t+(f t-f u)*ht
      have L (u : Fˣ) (hne : u ≠ t) := (mul_eq_zero.mp (H u)).resolve_right (diff hne)
      obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp (show 2 < ((univ : Finset Fˣ).erase t).card by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
      exfalso; apply h i j k hij hjk hik
      apply mul_left_cancel₀ h4
      linear_combination ((k:F)-i)*(L j (mem_erase.mp hj).1-L i (mem_erase.mp hi).1)-((j:F)-i)*(L k (mem_erase.mp hk).1-L i (mem_erase.mp hi).1)
end SRSegre
