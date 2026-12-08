import Lemmas.AxisExterior
namespace E7Spin12Sp1InstantonComplex
open AxisExterior
namespace AxisDelete
noncomputable section
private def kill (i : Fin 64) : CV →ₗ[ℂ] CV where
  toFun x j := if j=i then 0 else x j
  map_add' x y := by funext j; by_cases h : j=i <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j=i <;> simp [h]
private theorem kill_cb (i j : Fin 64) : kill i (cb j) = if j=i then 0 else cb j := by
  ext l; by_cases h : j=i <;> by_cases k : l=i <;> simp_all [kill,Pi.basisFun_apply,Pi.single_apply]
private theorem kill_alt {k} (i : Fin 64) (a : CF k) : cfAlt k (erase i a) = (cfAlt k a).compLinearMap (kill i) := by
  apply (cfAlt k).symm.injective
  funext t
  rw [LinearEquiv.symm_apply_apply,cfAlt_inv]
  change (if ∃ j, t.val j = i then 0 else a t) = cfAlt k a (fun j => kill i (cb (t.val j)))
  simp_rw [kill_cb]
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    symm; apply AlternatingMap.map_coord_zero _ j; simp [hj]
  · have hh (j) : t.val j ≠ i := fun hj => h ⟨j,hj⟩
    simp only [ite_eq_right (hh _)]
    exact (cfAlt_apply a t).symm
def pLin (p : Equiv.Perm (Fin 64)) : CV ≃ₗ[ℂ] CV := LinearEquiv.funCongrLeft ℂ ℂ p.symm
theorem pLin_cb (p : Equiv.Perm (Fin 64)) (i : Fin 64) : pLin p (cb i) = cb (p i) := by
  funext j; obtain ⟨l,rfl⟩ := p.surjective j
  change cb i (p.symm (p l)) = cb (p i) (p l)
  simp only [Equiv.symm_apply_apply,Pi.basisFun_apply,Pi.single_apply,Equiv.apply_eq_iff_eq]
private theorem dilute {k} (p : Equiv.Perm (Fin 64)) (i : Fin 64) (a : CF k) : (cpull (pLin p) k) (erase (p i) a) = erase i (cpull (pLin p) k a) := by
  funext t
  rw [cpull_apply,kill_alt,AlternatingMap.compLinearMap_apply]
  simp_rw [pLin_cb,kill_cb,Equiv.apply_eq_iff_eq]
  change _ = if ∃ j, t.val j = i then 0 else _
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    apply AlternatingMap.map_coord_zero _ j; simp [hj]
  · have hh (j) : t.val j ≠ i := fun hj => h ⟨j,hj⟩
    rw [cpull_apply]
    simp_rw [ite_eq_right (hh _),pLin_cb]
theorem erased_rank {k} (p : Equiv.Perm (Fin 64)) (i : Fin 64) (S : Submodule ℂ (CF k)) (h : S.map (cpull (pLin p) k).toLinearMap = S) : Module.finrank ℂ (S.map (erase (p i))) = Module.finrank ℂ (S.map (erase i)) := by
  let e := cpull (pLin p) k
  have he : (S.map (erase (p i))).map e.toLinearMap = (S.map e.toLinearMap).map (erase i) := by
    ext x; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,(dilute p i a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,dilute p i a⟩
  rw [h] at he
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective (S.map (erase (p i)))).finrank_eq).trans (congrArg (fun s : Submodule ℂ (CF k) => Module.finrank ℂ s) he)
end
end AxisDelete
end E7Spin12Sp1InstantonComplex
