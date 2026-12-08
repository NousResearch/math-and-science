import Lemmas.AxisPull
namespace E7Su8InstantonComplex
noncomputable section
private def AxisKill (i : Fin 70) : AxisV →ₗ[ℂ] AxisV where
  toFun x j := if j=i then 0 else x j
  map_add' x y := by funext j; by_cases h : j=i <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j=i <;> simp [h]
private theorem AxisKillCb (i j : Fin 70) : AxisKill i (AxisCb j) = if j=i then 0 else AxisCb j := by
  ext l; by_cases h : j=i <;> by_cases k : l=i <;> simp_all [AxisKill,Pi.basisFun_apply,Pi.single_apply]
private theorem AxisKillAlt {k} (i : Fin 70) (a : CF k) : AxisCfAlt k (erase i a) = (AxisCfAlt k a).compLinearMap (AxisKill i) := by
  apply (AxisCfAlt k).symm.injective; funext t
  rw [LinearEquiv.symm_apply_apply,AxisCfInv]
  change (if ∃ j, t.val j = i then 0 else a t) = AxisCfAlt k a (fun j => AxisKill i (AxisCb (t.val j)))
  simp_rw [AxisKillCb]; split_ifs with h
  · obtain ⟨j,hj⟩ := h; symm; apply AlternatingMap.map_coord_zero _ j; simp [hj]
  · have hh (j) : t.val j ≠ i := fun hj => h ⟨j,hj⟩
    simp only [ite_eq_right (hh _)]; exact (AxisCfApply a t).symm
private theorem AxisDilute {k} (f : Fin 70 → Fin 70) (inj : Function.Injective f) (s : Fin 70 → ℂ) (e : AxisV ≃ₗ[ℂ] AxisV) (he : ∀ j, e (AxisCb j) = s j • AxisCb (f j)) (i : Fin 70) (a : CF k) : AxisPull e k (erase (f i) a) = erase i (AxisPull e k a) := by
  funext t; rw [AxisPullApply,AxisKillAlt,AlternatingMap.compLinearMap_apply]
  simp_rw [he,map_smul,AxisKillCb,inj.eq_iff]
  change _ = if ∃ j, t.val j = i then 0 else _
  split_ifs with h
  · obtain ⟨j,hj⟩ := h; apply AlternatingMap.map_coord_zero _ j; simp [hj]
  · have hh (j) : t.val j ≠ i := fun hj => h ⟨j,hj⟩
    rw [AxisPullApply]; simp_rw [ite_eq_right (hh _),he]
theorem AxisErasedRank {k} (f : Fin 70 → Fin 70) (inj : Function.Injective f) (s : Fin 70 → ℂ) (e : AxisV ≃ₗ[ℂ] AxisV) (he : ∀ j, e (AxisCb j) = s j • AxisCb (f j)) (i : Fin 70) (S : Submodule ℂ (CF k)) (h : S.map (AxisPull e k).toLinearMap = S) : Module.finrank ℂ (S.map (erase (f i))) = Module.finrank ℂ (S.map (erase i)) := by
  let E := AxisPull e k
  have hd : (S.map (erase (f i))).map E.toLinearMap = (S.map E.toLinearMap).map (erase i) := by
    ext x; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,(AxisDilute f inj s e he i a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,AxisDilute f inj s e he i a⟩
  rw [h] at hd
  exact ((Submodule.equivMapOfInjective E.toLinearMap E.injective (S.map (erase (f i)))).finrank_eq).trans (congrArg (fun s : Submodule ℂ (CF k) => Module.finrank ℂ s) hd)
end
end E7Su8InstantonComplex
