import Lemmas.CMIdealFactors
import Lemmas.CMIdealOrbit
open UpperHalfPlane Polynomial
namespace V7
noncomputable section
private def cmBeta (p : ℕ) (t : ℤ) : ℂ := ⟨(t:ℝ)/2,Real.sqrt (4*(p:ℝ)-(t:ℝ)^2)/2⟩
private lemma cmBeta_quad {p:ℕ} {t:ℤ} (hD : 0 < 4*(p:ℝ)-(t:ℝ)^2) : (cmBeta p t)^2-t*(cmBeta p t)+p=0 := by
  have hs := Real.sq_sqrt hD.le
  simp only [pow_two] at hs
  apply Complex.ext <;> simp [cmBeta,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith
/-- From congruence roots to a family of complex double roots with both paired scalar roots, losing at most two complex exceptions. -/
theorem cmIdealFamily (hsep : CMHighSeparation) {p:ℕ} [Fact p.Prime] (t : ℤ) (ht : (t:ZMod p)≠0) (hD : 0 < 4*(p:ℝ)-(t:ℝ)^2) (L : Finset ℕ) (hL : ∀ l ∈ L, 0 < l ∧ l < p ∧ (l:ℝ) < Real.sqrt (4*(p:ℝ)-(t:ℝ)^2)/2 ∧ ∃ r : ZMod l, r^2-(t:ZMod l)*r+p=0) (F : R6[X]) (P : (R6[X])[X]) (hF : FProduct p F) (hP : CProduct p P) : ∃ (S : Finset ℂ) (β γ : ℂ), L.card ≤ S.card+2 ∧ β*γ=p ∧ β+γ=t ∧ (∏ s : S, (X-C s.val)^2) ∣ F.map rc ∧ ∀ (s:S) (b:ℂ), b=β ∨ b=γ → P.eval₂ (eval₂RingHom rc s.val) (b^2*(s.val*(s.val-1728)))=0 := by
  classical
  let β := cmBeta p t
  have hβ : β^2-(t:ℂ)*β+p=0 := cmBeta_quad hD
  let r (l:L) : ℤ := ((Classical.choose (hL l.val l.property).2.2.2).val : ℕ)
  have hr (l : L) : (l.val:ℤ) ∣ (r l)^2 - t*(r l)+p := by
    have : NeZero l.val := ⟨(hL l.val l.property).1.ne'⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have H := Classical.choose_spec (hL l.val l.property).2.2.2
    simpa [r,ZMod.natCast_zmod_val] using H
  have hℓ (l:L) : (0:ℝ) < l.val := by exact_mod_cast (hL l.val l.property).1
  have small (l:L) : (l.val:ℝ)<β.im := (hL l.val l.property).2.2.1
  let z (l:L) : ℍ := ⟨(β-r l)/l.val,by simp only [Complex.div_natCast_im,Complex.sub_im,Complex.intCast_im,sub_zero]; exact div_pos ((hℓ l).trans (small l)) (hℓ l)⟩
  have high (l:L) : 1<(z l).im := by change 1 < ((β-r l)/l.val).im; simp only [Complex.div_natCast_im,Complex.sub_im,Complex.intCast_im,sub_zero]; exact (one_lt_div (hℓ l)).mpr (small l)
  let j (l:L) := jp (z l)
  have hinj : Function.Injective j := by
    intro l m h
    obtain ⟨g,hg⟩ := hsep (z l) (z m) (high l) (high m) h
    exact Subtype.ext (cmIdealOrbit (hL _ l.property).1 (hL _ m.property).1 (small l) (small m) (r l) (r m) (z l) (z m) rfl rfl g hg)
  let T := Finset.univ.image j
  let E : Finset ℂ := {0,1728}
  let S := T \ E
  have hcard : T.card = L.card := by simp [T,Finset.card_image_of_injective _ hinj]
  have hcount := Finset.card_sdiff_add_card_inter T E
  have hbad : (T ∩ E).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have get (s:S) : (X-C s.val)^2 ∣ F.map rc ∧ ∀ b : ℂ, b=β ∨ b=t-β → P.eval₂ (eval₂RingHom rc s.val) (b^2*(s.val*(s.val-1728)))=0 := by
    obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp s.property
    obtain ⟨l,_,hlj⟩ := Finset.mem_image.mp hm
    have hlZ : (l.val:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (hL _ l.property).1 (hL _ l.property).2.1)
    have he : (l.val:ℂ)*(z l:ℂ)+r l=β := by change _*((β-r l)/l.val)+_=_; field_simp [show (l.val:ℂ)≠0 by exact_mod_cast (hℓ l).ne'];ring
    obtain ⟨hd,hp⟩ := cmIdealFactors t (r l) l.val hlZ ht (hr l) β (z l) he hβ F P hF hP
    change jp (z l) = s.val at hlj
    rw [hlj] at hd hp
    exact ⟨hd (by intro h; exact hne (by simp [E,h])) (by intro h;exact hne (by simp [E,h])),hp⟩
  refine ⟨S,β,(t:ℂ)-β,?_,by linear_combination -hβ,by ring,?_,fun s => (get s).2⟩
  · change L.card ≤ (T \ E).card+2; omega
  · apply Fintype.prod_dvd_of_coprime _ (fun s => (get s).1)
    intro a b hab
    exact (pairwise_coprime_X_sub_C (show Function.Injective (fun s:S => s.val) from Subtype.val_injective) hab).pow
end
end V7
