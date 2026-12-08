import Lemmas.Model
namespace E8So16InstantonComplex
noncomputable section
open Module LinearMap
lemma projected_rank_formula {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : Submodule ℝ E) (B : Submodule ℝ F) (T : E →ₗ[ℝ] F) (hab : ∀ a ∈ A, T a ∈ B) :
  finrank ℝ (range ((Bᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Bᗮ).comp (T.comp Aᗮ.subtype))) = finrank ℝ ↥(B ⊔ range T) - finrank ℝ B := by
  let P := (Bᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Bᗮ)
  have hk : ker P = B := Bᗮ.ker_orthogonalProjectionOnto.trans B.orthogonal_orthogonal
  have range_eq : range (P.comp (T.comp Aᗮ.subtype)) = range (P.comp T) := by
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
  change finrank ℝ (range (P.comp (T.comp Aᗮ.subtype))) = _
  rw [range_eq,LinearMap.range_comp]
  have h := (P.domRestrict (range T)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,hk,← Submodule.finrank_map_subtype_eq (range T),Submodule.map_comap_subtype,inf_comm] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq B (range T)
  omega
lemma d2_rank_ideal (x : V) : finrank ℝ (range (d2 x)) = finrank ℝ ↥(W3 ⊔ range (wedge1 (k:=2) x)) - finrank ℝ W3 := projected_rank_formula so16Subspace W3 (wedge1 x) (fun u hu => Submodule.subset_span ⟨x,u,hu,rfl⟩)
lemma d3_rank_ideal (x : V) : finrank ℝ (range (d3 x)) = finrank ℝ ↥(W4 ⊔ range (wedge1 (k:=3) x)) - finrank ℝ W4 := projected_rank_formula W3 W4 (wedge1 x) (fun u hu => Submodule.subset_span ⟨x,u,hu,rfl⟩)
end
end E8So16InstantonComplex
