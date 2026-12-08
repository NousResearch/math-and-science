import Lemmas.Frozen
namespace F4Sp3Sp1InstantonComplex
noncomputable section
def rRank {k : ℕ} (S : Submodule ℝ (Form (k+1))) (x : V) := Module.finrank ℝ (LinearMap.range (S.mkQ.comp (wedge1 (k:=k) x)))
private lemma rankP {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (S : Submodule ℝ F) (L : E →ₗ[ℝ] F) : Module.finrank ℝ (LinearMap.range ((Sᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Sᗮ).comp L)) = Module.finrank ℝ (LinearMap.range (S.mkQ.comp L)) := by
  let P := (Sᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Sᗮ)
  have he : P.ker = S := by change Sᗮ.orthogonalProjectionOnto.ker = S; rw [Submodule.ker_orthogonalProjectionOnto,Submodule.orthogonal_orthogonal]
  have h := (P.comp L).finrank_range_add_finrank_ker
  have h' := (S.mkQ.comp L).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,he] at h; rw [LinearMap.ker_comp,Submodule.ker_mkQ] at h'
  change Module.finrank ℝ (P.comp L).range = _; omega
private lemma rankPD {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : Submodule ℝ E) (S : Submodule ℝ F) (L : E →ₗ[ℝ] F) (h : ∀ a ∈ T, L a ∈ S) : Module.finrank ℝ (LinearMap.range ((Sᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Sᗮ).comp (L.comp Tᗮ.subtype))) = Module.finrank ℝ (LinearMap.range (S.mkQ.comp L)) := by
  let P := (Sᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Sᗮ)
  have he : (P.comp (L.comp Tᗮ.subtype)).range = (P.comp L).range := by
    ext b; constructor
    · rintro ⟨a,rfl⟩; exact ⟨a.val,rfl⟩
    · rintro ⟨a,rfl⟩; refine ⟨Tᗮ.orthogonalProjectionOnto a,?_⟩
      rw [Submodule.orthogonalProjectionOnto_orthogonal]
      change P (L (a-T.starProjection a)) = P (L a)
      have hz : P (L (T.starProjection a)) = 0 := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (h _ (T.orthogonalProjectionOnto a).property)
      rw [map_sub,map_sub,hz,sub_zero]
  change Module.finrank ℝ (P.comp (L.comp Tᗮ.subtype)).range = _
  rw [he]; exact rankP S L
theorem real_quotient_ranks (x : V) : Module.finrank ℝ (LinearMap.range (d1 x)) = rRank sp3sp1Subspace x ∧ Module.finrank ℝ (LinearMap.range (d2 x)) = rRank W3 x ∧ Module.finrank ℝ (LinearMap.range (d3 x)) = rRank W4 x := by
  exact ⟨rankP sp3sp1Subspace _,rankPD sp3sp1Subspace W3 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩),rankPD W3 W4 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩)⟩
end
end F4Sp3Sp1InstantonComplex
