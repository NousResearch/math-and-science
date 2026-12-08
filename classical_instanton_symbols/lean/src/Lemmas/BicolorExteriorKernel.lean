import Lemmas.BicolorWordPresentation

namespace CartanClassicalInstantonSymbols
namespace Bicolor

variable {k : ℕ} {E : Type*}
/-- Exterior words before the right-action relations. -/
inductive ExteriorSign (k : ℕ) (E : Type*) : Free k E → Prop
| swap (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (hp : Adj p) :
  ExteriorSign k E (letter (c ∘ p) (x ∘ p) + letter c x)
noncomputable def signs (k : ℕ) (E : Type*) := Submodule.span ℂ {z | ExteriorSign k E z}
abbrev ExteriorWords (k : ℕ) (E : Type*) := Free k E ⧸ signs k E
noncomputable def wedgeWord (c : Fin k → Bool) (x : Fin k → E) : ExteriorWords k E := (signs k E).mkQ (letter c x)

theorem signs_le (k : ℕ) (E : Type*) : signs k E ≤ relations k E := by
  apply Submodule.span_le.mpr
  intro z hz; cases hz with | swap c x p hp => exact Submodule.subset_span (Generator.exterior c x p hp)

theorem wedgeWord_swap (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (hp : Adj p) :
    wedgeWord (c ∘ p) (x ∘ p) = -wedgeWord c x := by
  apply eq_neg_of_add_eq_zero_left
  change (signs k E).mkQ _ + (signs k E).mkQ _ = 0
  rw [← map_add]; apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (ExteriorSign.swap c x p hp)

/-- The diagonal `x_i y_i` and the off-diagonal `x_i y_j + x_j y_i`, surrounded by arbitrary letters. -/
inductive RightGenerator (k : ℕ) (E : Type*) : ExteriorWords k E → Prop
| diag (c : Fin k → Bool) (x : Fin k → E) (i j : Fin k) (adj : j.val = i.val+1) (mixed : c i ≠ c j) (same : x i = x j) :
  RightGenerator k E (wedgeWord c x)
| binom (c : Fin k → Bool) (x : Fin k → E) (i j : Fin k) (adj : j.val = i.val+1) (mixed : c i ≠ c j) (distinct : x i ≠ x j) :
  RightGenerator k E (wedgeWord c x + wedgeWord c (x ∘ Equiv.swap i j))
noncomputable def rightIdeal (k : ℕ) (E : Type*) := Submodule.span ℂ {z | RightGenerator k E z}

variable [LinearOrder E]
noncomputable def exteriorMap (k : ℕ) (E : Type*) [LinearOrder E] : ExteriorWords k E →ₗ[ℂ] Model k E :=
  (signs k E).liftQ (straighten k E) ((bicolor_kernel_presentation k E).1 ▸ signs_le k E)
@[simp] theorem exteriorMap_wedgeWord (c : Fin k → Bool) (x : Fin k → E) :
    exteriorMap k E (wedgeWord c x) = normal (count c) x := straighten_letter c x

theorem rightIdeal_le_ker (k : ℕ) (E : Type*) [LinearOrder E] : rightIdeal k E ≤ (exteriorMap k E).ker := by
  apply Submodule.span_le.mpr; intro z hz
  cases hz with
  | diag c x i j ha _ hs =>
    have he : ¬Function.Injective x := fun h => (by intro (hij : i = j); subst j; omega : i ≠ j) (h hs)
    simp [LinearMap.mem_ker, normal, he]
  | binom c x i j ha _ _ =>
    have he : i ≠ j := by rintro rfl; omega
    simp [LinearMap.mem_ker, bicolor_normal_perm (Equiv.swap i j), sgn_swap he]

theorem exchange_mem (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (hp : Adj p) :
    wedgeWord (c ∘ p) x - wedgeWord c x ∈ rightIdeal k E := by
  obtain ⟨i,j,ha,rfl⟩ := hp
  by_cases hc : c i = c j
  · have hh : c ∘ Equiv.swap i j = c := by
      funext l; by_cases h : l = i
      · subst l; simpa using hc.symm
      · by_cases h' : l = j
        · subst l; simpa using hc
        · simp [Equiv.swap_apply_of_ne_of_ne h h']
    simp [hh]
  · by_cases he : x i = x j
    · apply Submodule.sub_mem
      · exact Submodule.subset_span (RightGenerator.diag _ _ i j ha (by simpa using Ne.symm hc) he)
      · exact Submodule.subset_span (RightGenerator.diag _ _ i j ha hc he)
    · have hswap := wedgeWord_swap (c ∘ Equiv.swap i j) x (Equiv.swap i j) ⟨i,j,ha,rfl⟩
      have hh : (c ∘ Equiv.swap i j) ∘ Equiv.swap i j = c := by funext l; simp
      rw [hh] at hswap
      have hm : -(wedgeWord c x + wedgeWord c (x ∘ Equiv.swap i j)) ∈ rightIdeal k E :=
        Submodule.neg_mem _ (Submodule.subset_span (RightGenerator.binom c x i j ha hc he))
      rw [hswap] at hm
      convert hm using 1; abel
end Bicolor

open Bicolor in
theorem bicolor_exterior_kernel (k : ℕ) (E : Type*) [LinearOrder E] :
    (exteriorMap k E).ker = rightIdeal k E ∧ Function.Surjective (exteriorMap k E) := by
  constructor
  · apply le_antisymm _ (rightIdeal_le_ker k E)
    rw [exteriorMap, Submodule.ker_liftQ, (bicolor_kernel_presentation k E).1, relations, Submodule.map_span]
    apply Submodule.span_le.mpr; rintro _ ⟨v,hv,rfl⟩
    change Generator k E v at hv
    cases hv with
    | exterior c x p hp =>
      have h : letter (c ∘ p) (x ∘ p) + letter c x ∈ signs k E := Submodule.subset_span (ExteriorSign.swap c x p hp)
      rw [show (signs k E).mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h]; exact Submodule.zero_mem _
    | exchange c x p hp => rw [map_sub]; exact exchange_mem c x p hp
  · intro z; obtain ⟨v,rfl⟩ := (bicolor_kernel_presentation k E).2 z
    exact ⟨(signs k E).mkQ v,rfl⟩

namespace Bicolor
noncomputable def exteriorQuotEquiv (k : ℕ) (E : Type*) [LinearOrder E] :
    (ExteriorWords k E ⧸ rightIdeal k E) ≃ₗ[ℂ] Model k E :=
  ((rightIdeal k E).quotEquivOfEq _ (bicolor_exterior_kernel k E).1.symm).trans
    ((exteriorMap k E).quotKerEquivOfSurjective (bicolor_exterior_kernel k E).2)
end Bicolor
end CartanClassicalInstantonSymbols
