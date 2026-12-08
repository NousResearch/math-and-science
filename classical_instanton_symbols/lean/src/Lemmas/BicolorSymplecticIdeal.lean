import Lemmas.BicolorInsertion
namespace CartanClassicalInstantonSymbols.Bicolor
variable {k : ℕ} {E : Type*} [LinearOrder E] {I : Type*} [Fintype I]
/-- Polynomial degree `k+2`, exterior degree `k`. -/
abbrev Shifted (k : ℕ) (E : Type*) [LinearOrder E] := (Fin (k+3) × (Fin k ↪o E)) →₀ ℂ
noncomputable def omegaColumn (u v : I → E) (a : Fin (k+3)) (x : Fin k → E) : Model (k+2) E :=
  ∑ i, normal a (Fin.cons (u i) (Fin.cons (v i) x))
noncomputable def lefschetz (u v : I → E) : Shifted k E →ₗ[ℂ] Model (k+2) E :=
  Finsupp.linearCombination ℂ (fun z => omegaColumn u v z.1 z.2)

/-- The three left-action quadrics prefixed to an arbitrary tail exterior word. -/
noncomputable def quadXX (u v : I → E) (c : Fin k → Bool) (x : Fin k → E) : ExteriorWords (k+2) E :=
  ∑ i, wedgeWord (Fin.cons true (Fin.cons true c)) (Fin.cons (u i) (Fin.cons (v i) x))
noncomputable def quadYY (u v : I → E) (c : Fin k → Bool) (x : Fin k → E) : ExteriorWords (k+2) E :=
  ∑ i, wedgeWord (Fin.cons false (Fin.cons false c)) (Fin.cons (u i) (Fin.cons (v i) x))
noncomputable def quadXY (u v : I → E) (c : Fin k → Bool) (x : Fin k → E) : ExteriorWords (k+2) E :=
  ∑ i, (wedgeWord (Fin.cons true (Fin.cons false c)) (Fin.cons (u i) (Fin.cons (v i) x)) -
    wedgeWord (Fin.cons true (Fin.cons false c)) (Fin.cons (v i) (Fin.cons (u i) x)))

@[simp] theorem map_quadXX (u v : I → E) (c : Fin k → Bool) (x : Fin k → E) :
  exteriorMap (k+2) E (quadXX u v c x) = omegaColumn u v (advance true (advance true (count c))) x := by simp [quadXX, omegaColumn]
@[simp] theorem map_quadYY (u v : I → E) (c : Fin k → Bool) (x : Fin k → E) :
  exteriorMap (k+2) E (quadYY u v c x) = omegaColumn u v (advance false (advance false (count c))) x := by simp [quadYY, omegaColumn]

private theorem normal_switch (a : Fin (k+3)) (e f : E) (x : Fin k → E) :
    normal a (Fin.cons f (Fin.cons e x)) = -normal a (Fin.cons e (Fin.cons f x)) := by
  have hh : Fin.cons e (Fin.cons f x) ∘ Equiv.swap (0 : Fin (k+2)) 1 = Fin.cons f (Fin.cons e x) := Matrix.cons_cons_comp_swap_zero_one e f x
  rw [← hh, bicolor_normal_perm, sgn_swap (by exact Fin.zero_ne_one : (0 : Fin (k+2)) ≠ 1), neg_one_smul]

@[simp] theorem map_quadXY (u v : I → E) (c : Fin k → Bool) (x : Fin k → E) :
    exteriorMap (k+2) E (quadXY u v c x) = (2 : ℂ) • omegaColumn u v (advance true (advance false (count c))) x := by
  simp only [quadXY, omegaColumn, map_sum, map_sub, exteriorMap_wedgeWord, count_cons, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _; rw [normal_switch _ (u i) (v i) x, sub_neg_eq_add, two_smul]

inductive LeftGenerator (u v : I → E) : ExteriorWords (k+2) E → Prop
| xx (c : Fin k → Bool) (x : Fin k → E) : LeftGenerator u v (quadXX u v c x)
| yy (c : Fin k → Bool) (x : Fin k → E) : LeftGenerator u v (quadYY u v c x)
| xy (c : Fin k → Bool) (x : Fin k → E) : LeftGenerator u v (quadXY u v c x)
noncomputable def leftIdeal (u v : I → E) : Submodule ℂ (ExteriorWords (k+2) E) := Submodule.span ℂ {z | LeftGenerator u v z}

private theorem factor (a : Fin (k+3)) : ∃ t : Fin (k+1), (a = advance false (advance false t)) ∨ (a = advance true (advance false t)) ∨ (a = advance true (advance true t)) := by
  by_cases h : a.val = 0
  · exact ⟨0, Or.inl (Fin.ext (by simpa [advance] using h))⟩
  · by_cases h' : a.val = 1
    · exact ⟨0, Or.inr (Or.inl (Fin.ext (by simpa [advance] using h')))⟩
    · refine ⟨⟨a.val - 2, by omega⟩, Or.inr (Or.inr (Fin.ext ?_))⟩
      simp [advance]; omega

private theorem omegaColumn_mem (u v : I → E) (a : Fin (k+3)) (x : Fin k → E) : omegaColumn u v a x ∈ (lefschetz (k := k) u v).range := by
  classical
  obtain ⟨t,ht⟩ := factor a
  suffices H : ∀ b d, omegaColumn u v (advance b (advance d t)) x ∈ (lefschetz (k := k) u v).range by
    rcases ht with rfl | rfl | rfl <;> apply H
  intro b d
  by_cases hx : Function.Injective x
  · use sgn (Tuple.sort x) • Finsupp.single (advance b (advance d t), sortedEmb x hx) (1 : ℂ)
    simp only [lefschetz, map_smul, Finsupp.linearCombination_single, one_smul, omegaColumn, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    have he : sgn (Tuple.sort x) • normal t (sortedEmb x hx) = normal t x := by
      rw [normal_increasing]; simp [normal,hx]
    simpa only [map_smul, insert_normal] using congrArg (fun w : Model k E => insert b (u i) (insert d (v i) w)) he
  · use 0; rw [map_zero]; unfold omegaColumn
    apply Eq.symm; apply Finset.sum_eq_zero; intro i _
    rw [← insert_normal, ← insert_normal]; simp [normal, hx]

private theorem column_in_map (u v : I → E) (a : Fin (k+3)) (x : Fin k ↪o E) :
    omegaColumn u v a x ∈ (leftIdeal u v).map (exteriorMap (k+2) E) := by
  obtain ⟨t, ht⟩ := factor a
  rcases ht with rfl | rfl | rfl
  · refine ⟨quadYY u v (prefixColor t) x, Submodule.subset_span (LeftGenerator.yy _ _), ?_⟩; simp
  · refine ⟨(2 : ℂ)⁻¹ • quadXY u v (prefixColor t) x, Submodule.smul_mem _ _ (Submodule.subset_span (LeftGenerator.xy _ _)), ?_⟩
    simp [smul_smul]
  · refine ⟨quadXX u v (prefixColor t) x, Submodule.subset_span (LeftGenerator.xx _ _), ?_⟩; simp
end CartanClassicalInstantonSymbols.Bicolor
namespace CartanClassicalInstantonSymbols
open Bicolor in
theorem bicolor_omega_image {k : ℕ} {E I : Type*} [LinearOrder E] [Fintype I] (u v : I → E) :
    (leftIdeal (k := k) u v).map (exteriorMap (k+2) E) = (lefschetz u v).range := by
  apply le_antisymm
  · rw [leftIdeal, Submodule.map_span]; apply Submodule.span_le.mpr
    rintro z ⟨w, hw, rfl⟩; change LeftGenerator u v w at hw
    cases hw with
    | xx c x => rw [map_quadXX]; apply omegaColumn_mem
    | yy c x => rw [map_quadYY]; apply omegaColumn_mem
    | xy c x => rw [map_quadXY]; exact Submodule.smul_mem _ _ (omegaColumn_mem _ _ _ _)
  · rw [lefschetz, Finsupp.range_linearCombination]; apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,x⟩,rfl⟩; exact column_in_map u v a x

namespace Bicolor
variable {k : ℕ} {E I : Type*} [LinearOrder E] [Fintype I]
noncomputable def primitiveMap (u v : I → E) := ((lefschetz (k := k) u v).range.mkQ).comp (exteriorMap (k+2) E)

theorem primitive_kernel (u v : I → E) : (primitiveMap (k := k) u v).ker = leftIdeal u v ⊔ rightIdeal (k+2) E := by
  rw [primitiveMap, LinearMap.ker_comp, Submodule.ker_mkQ, ← bicolor_omega_image, Submodule.comap_map_eq, (bicolor_exterior_kernel (k+2) E).1]

theorem primitive_surjective (u v : I → E) : Function.Surjective (primitiveMap (k := k) u v) :=
  (lefschetz u v).range.mkQ_surjective.comp (bicolor_exterior_kernel (k+2) E).2

/-- Full colored exterior quotient, not just its dimension or a spanning family. -/
noncomputable def primitiveQuotEquiv (u v : I → E) :
    (ExteriorWords (k+2) E ⧸ (leftIdeal u v ⊔ rightIdeal (k+2) E)) ≃ₗ[ℂ] (Model (k+2) E ⧸ (lefschetz u v).range) :=
  ((leftIdeal u v ⊔ rightIdeal (k+2) E).quotEquivOfEq _ (primitive_kernel u v).symm).trans
    ((primitiveMap u v).quotKerEquivOfSurjective (primitive_surjective u v))
end Bicolor
end CartanClassicalInstantonSymbols
