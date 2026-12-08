import Lemmas.BicolorNormalForm

namespace CartanClassicalInstantonSymbols
namespace Bicolor

variable {k : ℕ} {E : Type*}

theorem wordClass_repeat (c : Fin k → Bool) (x : Fin k → E) (hx : ¬Function.Injective x) : wordClass c x = 0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hx
  have he : x ∘ Equiv.swap i j = x := by
    funext l; by_cases h : l = i
    · subst l; simpa using hij.symm
    · by_cases h' : l = j
      · subst l; simpa using hij
      · simp [Equiv.swap_apply_of_ne_of_ne h h']
  have h := bicolor_class_perm (Equiv.swap i j) c x
  rw [he, sgn_swap hne, neg_one_smul] at h
  have hh : (2 : ℂ) • wordClass c x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact h.symm
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem class_prefix (c : Fin k → Bool) (x : Fin k → E) : wordClass (prefixColor (count c)) x = wordClass c x := by
  obtain ⟨p,hp⟩ := (bicolor_color_orbit c (prefixColor (count c))).mp (by simp)
  rw [← hp, class_color_perm]

variable [LinearOrder E]
noncomputable def straighten (k : ℕ) (E : Type*) [LinearOrder E] : Free k E →ₗ[ℂ] Model k E :=
  Finsupp.linearCombination ℂ (fun w : Word k E => normal (count w.1) w.2)

@[simp] theorem straighten_letter (c : Fin k → Bool) (x : Fin k → E) : straighten k E (letter c x) = normal (count c) x := by
  simp [straighten, letter, Finsupp.linearCombination_single]

/-- Write each normal basis vector as its ordered prefix-colored word. -/
noncomputable def representatives (k : ℕ) (E : Type*) [LinearOrder E] : Model k E →ₗ[ℂ] Free k E :=
  Finsupp.linearCombination ℂ (fun z : Key k E => letter (prefixColor z.1) z.2)

theorem representatives_normal (c : Fin k → Bool) (x : Fin k → E) :
    (relations k E).mkQ (representatives k E (normal (count c) x)) = wordClass c x := by
  classical
  by_cases hx : Function.Injective x
  · simp only [normal, dite_eq_left hx, map_smul]
    rw [show representatives k E (Finsupp.single (count c, sortedEmb x hx) 1) = letter (prefixColor (count c)) (sortedEmb x hx) by simp [representatives, Finsupp.linearCombination_single]]
    change sgn (Tuple.sort x) • wordClass (prefixColor (count c)) (x ∘ Tuple.sort x) = _
    rw [class_prefix, bicolor_class_perm, smul_smul]
    have he : sgn (Tuple.sort x) * sgn (Tuple.sort x) = 1 := by
      simpa only [sgn_inv] using (show sgn (Tuple.sort x)⁻¹ * sgn (Tuple.sort x) = 1 by rw [← sgn_mul, inv_mul_cancel, sgn_one])
    rw [he, one_smul]
  · simp [normal, hx, wordClass_repeat c x hx]

theorem straighten_representatives (k : ℕ) (E : Type*) [LinearOrder E] :
    (straighten k E).comp (representatives k E) = LinearMap.id := by
  apply Finsupp.lhom_ext; rintro ⟨a,x⟩ b
  simp [representatives, Finsupp.linearCombination_single, Finsupp.smul_single]

theorem class_representatives_straighten (k : ℕ) (E : Type*) [LinearOrder E] :
    ((relations k E).mkQ.comp (representatives k E)).comp (straighten k E) = (relations k E).mkQ := by
  apply Finsupp.lhom_ext; rintro ⟨c,x⟩ b
  have hh : Finsupp.single (c,x) b = b • letter c x := by simp [letter, Finsupp.smul_single]
  simp only [hh, map_smul, LinearMap.comp_apply, straighten_letter, representatives_normal]; rfl

end Bicolor

open Bicolor in
theorem bicolor_kernel_presentation (k : ℕ) (E : Type*) [LinearOrder E] :
    (straighten k E).ker = relations k E ∧ Function.Surjective (straighten k E) := by
  constructor
  · apply le_antisymm
    · intro v hv
      have hh := DFunLike.congr_fun (class_representatives_straighten k E) v
      have hz := LinearMap.mem_ker.mp hv
      simpa [LinearMap.comp_apply, hz] using hh.symm
    · apply Submodule.span_le.mpr
      intro z hz
      change Generator k E z at hz
      cases hz with
      | exterior c x p hp => simp [LinearMap.mem_ker, bicolor_normal_perm p, hp.sign]
      | exchange c x p hp => simp [LinearMap.mem_ker]
  · intro z; refine ⟨representatives k E z, ?_⟩
    exact DFunLike.congr_fun (straighten_representatives k E) z

namespace Bicolor
/-- Degreewise two-color presentation, with basis indexed by exponent and increasing tuple. -/
noncomputable def quotientEquiv (k : ℕ) (E : Type*) [LinearOrder E] : QuotSpace k E ≃ₗ[ℂ] Model k E :=
  ((relations k E).quotEquivOfEq _ (bicolor_kernel_presentation k E).1.symm).trans
    ((straighten k E).quotKerEquivOfSurjective (bicolor_kernel_presentation k E).2)

@[simp] theorem quotientEquiv_word {k : ℕ} {E : Type*} [LinearOrder E] (c : Fin k → Bool) (x : Fin k → E) :
    quotientEquiv k E (wordClass c x) = normal (count c) x := by
  change (straighten k E).quotKerEquivOfSurjective (bicolor_kernel_presentation k E).2 (Submodule.Quotient.mk (letter c x)) = _
  simp
end Bicolor
end CartanClassicalInstantonSymbols
