import Lemmas.Data
namespace G2So4InstantonObstruction
noncomputable section
theorem rankTransfer (ξ : V) : Module.finrank ℝ (LinearMap.range (d2 ξ)) + Module.finrank ℝ W3 = Module.finrank ℝ ↥(W3 ⊔ LinearMap.range (wedge1 (k := 2) ξ)) := by
  let w := wedge1 (k := 2) ξ
  let S := W3 ⊔ w.range
  let p : Form 3 →ₗ[ℝ] Q3 := Q3.orthogonalProjectionOnto
  let F := p.comp S.subtype
  have pz (z : Form 3) : p z = 0 ↔ z ∈ W3 := by
    change Q3.orthogonalProjectionOnto z = 0 ↔ _
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Q3, Submodule.orthogonal_orthogonal]
  have split (a : Form 2) : p (w a) = d2 ξ (Q2.orthogonalProjectionOnto a) := by
    let b : Form 2 := Q2.orthogonalProjectionOnto a
    have hb : a - b ∈ so4Subspace := by
      simpa only [b, Submodule.coe_orthogonalProjectionOnto_apply, Q2, Submodule.orthogonal_orthogonal] using (Submodule.sub_starProjection_mem_orthogonal (K := Q2) a)
    have hw : w (a - b) ∈ W3 := Submodule.subset_span (show ∃ (ζ : V) (ω : Form 2), ω ∈ so4Subspace ∧ w (a - b) = wedge1 ζ ω from ⟨ξ, _, hb, rfl⟩)
    have h := (pz _).2 hw
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  have hr : F.range = (d2 ξ).range := by
    apply le_antisymm
    · rintro _ ⟨⟨y,hy⟩,rfl⟩
      obtain ⟨x,hx,z,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
      exact ⟨Q2.orthogonalProjectionOnto a, by change _ = p (x + w a); rw [map_add, (pz _).2 hx, zero_add, split]⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨⟨w a.val, (show w.range ≤ S from le_sup_right) ⟨a.val,rfl⟩⟩,rfl⟩
  have hk : F.ker.map S.subtype = W3 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (pz _).1 (show F y = 0 from hy)
    · intro hx
      exact ⟨⟨x,(show W3 ≤ S from le_sup_left) hx⟩, (pz _).2 hx, rfl⟩
  have h := F.finrank_range_add_finrank_ker
  rwa [hr, ← S.finrank_map_subtype_eq F.ker, hk] at h
end
end G2So4InstantonObstruction
