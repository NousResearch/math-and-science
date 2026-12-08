import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex.Transport
noncomputable section
open Module LinearMap
theorem proj_rank {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (B : Submodule ℝ F) (T : E →ₗ[ℝ] F) :
  finrank ℝ (range ((Bᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Bᗮ).comp T)) = finrank ℝ ↥(B ⊔ range T) - finrank ℝ B := by
  let P := (Bᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Bᗮ)
  have hk : ker P = B := Bᗮ.ker_orthogonalProjectionOnto.trans B.orthogonal_orthogonal
  change finrank ℝ (range (P.comp T)) = _
  rw [LinearMap.range_comp]
  have h := (P.domRestrict (range T)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,hk,← Submodule.finrank_map_subtype_eq (range T),Submodule.map_comap_subtype,inf_comm] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq B (range T)
  omega
theorem proj_dom_rank {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : Submodule ℝ E) (B : Submodule ℝ F) (T : E →ₗ[ℝ] F) (hab : ∀ a ∈ A, T a ∈ B) :
  finrank ℝ (range ((Bᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Bᗮ).comp (T.comp Aᗮ.subtype))) = finrank ℝ ↥(B ⊔ range T) - finrank ℝ B := by
  let P := (Bᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Bᗮ)
  have hk : ker P = B := Bᗮ.ker_orthogonalProjectionOnto.trans B.orthogonal_orthogonal
  have he : range (P.comp (T.comp Aᗮ.subtype)) = range (P.comp T) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
    · rintro _ ⟨x,rfl⟩
      let y := Aᗮ.orthogonalProjectionOnto x
      have hy : x - (y:E) ∈ A := by simpa only [Submodule.orthogonal_orthogonal, Submodule.starProjection_apply] using Aᗮ.sub_starProjection_mem_orthogonal x
      have hz : P (T (x-(y:E))) = 0 := by apply LinearMap.mem_ker.mp; rw [hk]; exact hab _ hy
      refine ⟨y,?_⟩
      change P (T (y:E)) = P (T x)
      rw [map_sub,map_sub,sub_eq_zero] at hz
      exact hz.symm
  exact (congrArg (fun S : Submodule ℝ Bᗮ => finrank ℝ S) he).trans (proj_rank B T)
theorem projected_raw_ranks (x : V) : finrank ℝ (range (d1 x)) = finrank ℝ ↥(e7sp1Subspace ⊔ range (wedge1 (k:=1) x)) - finrank ℝ e7sp1Subspace ∧ finrank ℝ (range (d2 x)) = finrank ℝ ↥(W3 ⊔ range (wedge1 (k:=2) x)) - finrank ℝ W3 ∧ finrank ℝ (range (d3 x)) = finrank ℝ ↥(W4 ⊔ range (wedge1 (k:=3) x)) - finrank ℝ W4 := ⟨proj_rank e7sp1Subspace _,proj_dom_rank e7sp1Subspace W3 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩),proj_dom_rank W3 W4 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩)⟩
end
end E8E7Sp1InstantonComplex.Transport
