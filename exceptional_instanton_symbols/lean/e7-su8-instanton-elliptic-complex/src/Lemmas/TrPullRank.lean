import Lemmas.TrAlt
namespace E7Su8InstantonComplex
noncomputable section
theorem trPull_succ {k} (e : TrCV ≃ₗ[ℂ] TrCV) (S : Submodule ℂ (CF k)) : (csucc S).map (trPull e (k+1)).toLinearMap = csucc (S.map (trPull e k).toLinearMap) := by
  unfold csucc; rw [Submodule.map_iSup]
  have he (z : TrCV) : (S.map (cwedge z)).map (trPull e (k+1)).toLinearMap = (S.map (trPull e k).toLinearMap).map (cwedge (trPull1 e z)) := by
    ext y; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,(trPull_wedge e z a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,trPull_wedge e z a⟩
  simp_rw [he]
  apply le_antisymm
  · apply iSup_le; intro z; exact le_iSup (fun u : TrCV => (S.map (trPull e k).toLinearMap).map (cwedge u)) (trPull1 e z)
  · apply iSup_le; intro z; obtain ⟨u,rfl⟩ := (trPull1 e).surjective z; exact le_iSup (fun u : TrCV => (S.map (trPull e k).toLinearMap).map (cwedge (trPull1 e u))) u
theorem trPull_rank {k} (e : TrCV ≃ₗ[ℂ] TrCV) (S : Submodule ℂ (CF (k+1))) (z : TrCV) : cRank S z = cRank (S.map (trPull e (k+1)).toLinearMap) (trPull1 e z) := by
  let a := trPull e k; let b := trPull e (k+1)
  have he : (S.comap (cwedge z)).map a.toLinearMap = (S.map b.toLinearMap).comap (cwedge (trPull1 e z)) := by
    ext x; obtain ⟨y,rfl⟩ := a.surjective x
    change (a y ∈ (S.comap (cwedge z)).map a.toLinearMap) ↔ cwedge (trPull1 e z) (a y) ∈ S.map b.toLinearMap
    rw [←trPull_wedge]; constructor
    · rintro ⟨v,hv,h⟩; have h' : v = y := a.injective h; subst v; exact ⟨_,hv,rfl⟩
    · rintro ⟨v,hv,h⟩; have h' : v = cwedge z y := b.injective h; subst v; exact ⟨y,hv,rfl⟩
  have h := (Submodule.equivMapOfInjective a.toLinearMap a.injective (S.comap (cwedge z))).finrank_eq
  rw [he] at h
  have h1 := (S.mkQ.comp (cwedge z)).finrank_range_add_finrank_ker
  have h2 := ((S.map b.toLinearMap).mkQ.comp (cwedge (trPull1 e z))).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1 h2
  change Module.finrank ℂ (S.mkQ.comp (cwedge z)).range = Module.finrank ℂ ((S.map b.toLinearMap).mkQ.comp (cwedge (trPull1 e z))).range; omega
end
end E7Su8InstantonComplex
