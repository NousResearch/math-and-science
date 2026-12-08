import Lemmas.AltCF
import Lemmas.CoordinateIdealSucc
namespace F4Sp3Sp1InstantonComplex
noncomputable section
theorem cpull_succ {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℂ (CF k)) : (csucc S).map (cpull e (k+1)).toLinearMap = csucc (S.map (cpull e k).toLinearMap) := by
  unfold csucc; rw [Submodule.map_iSup]
  have he (z : CV) : (S.map (cwedge z)).map (cpull e (k+1)).toLinearMap = (S.map (cpull e k).toLinearMap).map (cwedge (cpull1 e z)) := by
    ext y; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,(cpull_wedge e z a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,cpull_wedge e z a⟩
  simp_rw [he]
  apply le_antisymm
  · apply iSup_le; intro z; exact le_iSup (fun u : CV => (S.map (cpull e k).toLinearMap).map (cwedge u)) (cpull1 e z)
  · apply iSup_le; intro z; obtain ⟨u,rfl⟩ := (cpull1 e).surjective z; exact le_iSup (fun u : CV => (S.map (cpull e k).toLinearMap).map (cwedge (cpull1 e u))) u
theorem cpull_rank {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℂ (CF (k+1))) (z : CV) : cRank S z = cRank (S.map (cpull e (k+1)).toLinearMap) (cpull1 e z) := by
  let a := cpull e k; let b := cpull e (k+1)
  have he : (S.comap (cwedge z)).map a.toLinearMap = (S.map b.toLinearMap).comap (cwedge (cpull1 e z)) := by
    ext x; obtain ⟨y,rfl⟩ := a.surjective x
    change (a y ∈ (S.comap (cwedge z)).map a.toLinearMap) ↔ cwedge (cpull1 e z) (a y) ∈ S.map b.toLinearMap
    rw [←cpull_wedge]; constructor
    · rintro ⟨v,hv,h⟩; have h' : v = y := a.injective h; subst v; exact ⟨_,hv,rfl⟩
    · rintro ⟨v,hv,h⟩; have h' : v = cwedge z y := b.injective h; subst v; exact ⟨y,hv,rfl⟩
  have h := (Submodule.equivMapOfInjective a.toLinearMap a.injective (S.comap (cwedge z))).finrank_eq
  rw [he] at h
  have h1 := (S.mkQ.comp (cwedge z)).finrank_range_add_finrank_ker
  have h2 := ((S.map b.toLinearMap).mkQ.comp (cwedge (cpull1 e z))).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1 h2
  change Module.finrank ℂ (S.mkQ.comp (cwedge z)).range = Module.finrank ℂ ((S.map b.toLinearMap).mkQ.comp (cwedge (cpull1 e z))).range; omega
end
end F4Sp3Sp1InstantonComplex
