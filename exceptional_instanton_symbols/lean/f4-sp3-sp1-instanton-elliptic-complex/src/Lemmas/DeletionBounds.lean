import Lemmas.Hyperplane
namespace F4Sp3Sp1InstantonComplex
private theorem single_at_hit' {k : ℕ} (i : Fin 28) (a : CF k) (t : HasT i k) : cwedge (Pi.single i (1:ℂ)) a t.val = (-1:ℂ)^(t.property.choose:ℕ) * a (delT t.val t.property.choose) := by
  classical
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * (Pi.single i (1:ℂ) : Fin 28 → ℂ) (t.val.val j) * a (delT t.val j)) = _
  rw [Finset.sum_eq_single_of_mem t.property.choose (Finset.mem_univ _)]
  · simp [t.property.choose_spec]
  · intro j _ hj; have h : t.val.val j ≠ i := fun e => hj (t.val.property.injective (e.trans t.property.choose_spec.symm)); simp [Pi.single_eq_of_ne h]
theorem single_wedge_ker_eq_erase {k : ℕ} (i : Fin 28) : (cwedge (k:=k) (Pi.single i 1)).ker = (erase (k:=k) i).ker := by
  classical
  obtain ⟨e,he⟩ := deletion_equiv i k
  ext a; constructor
  · intro ha; apply LinearMap.mem_ker.mpr; funext s
    by_cases h : hasI i s
    · change (if hasI i s then 0 else a s) = 0; simp [h]
    · let u : MissT i k := ⟨s,h⟩
      have hh := single_at_hit' i a (e.symm u)
      rw [←he,e.apply_symm_apply,LinearMap.mem_ker.mp ha] at hh
      change 0 = (-1:ℂ)^_ * a s at hh
      change (if hasI i s then 0 else a s) = 0
      rw [ite_eq_right h]; exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · intro ha; apply LinearMap.mem_ker.mpr; funext t
    by_cases h : hasI i t
    · let v : HasT i k := ⟨t,h⟩
      have h' := congrFun (LinearMap.mem_ker.mp ha) (e v).val
      change (if hasI i (e v).val then 0 else a (e v).val) = 0 at h'
      rw [ite_eq_right (e v).property] at h'
      have hh := single_at_hit' i a v
      rw [←he,h',mul_zero] at hh
      exact hh
    · change (∑ j : Fin (k+1), _ * _ * _) = 0
      apply Finset.sum_eq_zero; intro j _; have hj : t.val j ≠ i := fun q => h ⟨j,q⟩; simp [Pi.single_eq_of_ne hj]
private theorem map_nullity' {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (S : Submodule ℂ V) (f : V →ₗ[ℂ] W) : Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ f.ker : Submodule ℂ V) = Module.finrank ℂ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at h
  have he := (Submodule.equivMapOfInjective S.subtype S.subtype_injective (f.ker.comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he; omega
theorem deletion_successor_bound {k : ℕ} (i : Fin 28) (S : Submodule ℂ (CF k)) (T : Submodule ℂ (CF (k+1))) (h : S.map (cwedge (Pi.single i 1)) ≤ T) : Module.finrank ℂ (T.map (erase i)) + Module.finrank ℂ (S.map (erase i)) ≤ Module.finrank ℂ T := by
  have h1 := map_nullity' S (cwedge (Pi.single i 1))
  rw [single_wedge_ker_eq_erase] at h1
  have h2 := map_nullity' S (erase i)
  have h3 := map_nullity' T (erase i)
  have H := Submodule.finrank_mono (le_inf h (show S.map (cwedge (Pi.single i 1)) ≤ (erase i).ker by rw [←wedge_range_erase]; exact LinearMap.map_le_range))
  omega
end F4Sp3Sp1InstantonComplex
