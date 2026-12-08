import Lemmas.DeleteEquiv
namespace F4Sp3Sp1InstantonComplex
private theorem at_hit {k : ℕ} {i : Fin 28} (a : CF k) (t : IncTuple (k+1)) (h : hasI i t) : (cwedge (Pi.single i (1:ℂ)) a) t = (-1:ℂ)^(h.choose:ℕ) * a (delT t h.choose) := by
  classical
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * (Pi.single i (1:ℂ) : Fin 28 → ℂ) (t.val j) * a (delT t j)) = _
  rw [Finset.sum_eq_single_of_mem h.choose (Finset.mem_univ _)]
  · simp [h.choose_spec]
  · intro b _ hb; have hh : t.val b ≠ i := fun e => hb (t.property.injective (e.trans h.choose_spec.symm)); simp [Pi.single_eq_of_ne hh]
private theorem at_miss {k : ℕ} {i : Fin 28} (a : CF k) (t : IncTuple (k+1)) (h : ¬hasI i t) : (cwedge (Pi.single i (1:ℂ)) a) t = 0 := by
  change (∑ j : Fin (k+1), _ * _ * _) = 0
  apply Finset.sum_eq_zero; intro j _
  have hj : t.val j ≠ i := fun he => h ⟨j,he⟩
  simp [Pi.single_eq_of_ne hj]
theorem wedge_range_erase (i : Fin 28) (k : ℕ) : LinearMap.range (cwedge (k:=k) (Pi.single i 1)) = LinearMap.ker (erase (k:=k+1) i) := by
  classical
  obtain ⟨e,he⟩ := deletion_equiv i k
  ext b; constructor
  · rintro ⟨a,rfl⟩; change erase i (cwedge _ a) = 0; ext t
    by_cases h : hasI i t
    · simp [erase,hasI] at h ⊢; simp [h]
    · change (if hasI i t then 0 else (cwedge _ a) t) = 0
      simp only [h,ite_false]; exact at_miss _ _ h
  · intro hb
    let a : CF k := fun s => if hs : ¬hasI i s then
      let t := e.symm ⟨s,hs⟩; b t.val / (-1:ℂ)^(t.property.choose:ℕ) else 0
    refine ⟨a,?_⟩; ext t
    by_cases h : hasI i t
    · rw [at_hit a t h]
      let u : HasT i k := ⟨t,h⟩
      have ht := he u
      change (e u).val = delT t h.choose at ht
      rw [←ht]
      simp only [a, dite_eq_left (e u).property, Subtype.coe_eta,Equiv.symm_apply_apply]
      change (-1:ℂ)^(h.choose:ℕ) * (b t / (-1:ℂ)^(h.choose:ℕ)) = b t
      field_simp
    · rw [at_miss a t h]; have h' := congrFun (LinearMap.mem_ker.mp hb) t
      change (if hasI i t then 0 else b t) = 0 at h'
      simpa only [h,ite_false] using h'.symm
end F4Sp3Sp1InstantonComplex
