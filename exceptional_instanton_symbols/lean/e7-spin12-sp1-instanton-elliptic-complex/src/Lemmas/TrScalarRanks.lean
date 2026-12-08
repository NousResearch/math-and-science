import Lemmas.TrScalar
namespace E7Spin12Sp1InstantonComplex
noncomputable section
variable {ι κ : Type*}
theorem coordComplexify_comap (S : Submodule ℝ (EuclideanSpace ℝ κ)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : ∀ a, scalarCast (f a) = g (scalarCast a)) : coordComplexify (S.comap f) = (coordComplexify S).comap g := by
  ext z
  have hz : g z = scalarCast (f (scalarRe z)) + Complex.I • scalarCast (f (scalarIm z)) := calc
    g z = g (scalarCast (scalarRe z) + Complex.I • scalarCast (scalarIm z)) := congrArg g (scalarCast_decompose z)
    _ = _ := by rw [map_add,map_smul,←h,←h]
  change (f (scalarRe z) ∈ S ∧ f (scalarIm z) ∈ S) ↔ (scalarRe (g z) ∈ S ∧ scalarIm (g z) ∈ S)
  rw [hz]
  have har (a b : EuclideanSpace ℝ κ) : scalarRe (scalarCast a + Complex.I • scalarCast b) = a := by ext i; simp [scalarRe,scalarCast,Complex.mul_re]
  have hai (a b : EuclideanSpace ℝ κ) : scalarIm (scalarCast a + Complex.I • scalarCast b) = b := by ext i; simp [scalarIm,scalarCast,Complex.mul_im]
  rw [har,hai]
theorem coordComplexify_rank_mkQ [Fintype ι] [Fintype κ] (S : Submodule ℝ (EuclideanSpace ℝ κ)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : ∀ a, scalarCast (f a) = g (scalarCast a)) : Module.finrank ℝ (S.mkQ.comp f).range = Module.finrank ℂ ((coordComplexify S).mkQ.comp g).range := by
  have hr := (S.mkQ.comp f).finrank_range_add_finrank_ker
  have hc := ((coordComplexify S).mkQ.comp g).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at hr hc
  have he := coordComplexify_finrank (S.comap f)
  rw [coordComplexify_comap S f g h] at he
  have hd : Module.finrank ℝ (EuclideanSpace ℝ ι) = Module.finrank ℂ (ι → ℂ) := by simp
  omega
theorem scalarCast_wedge {k : ℕ} (x : V) (a : Form k) : scalarCast (wedge1 x a) = cwedge (scalarCast x) (scalarCast a) := by funext t; simp [scalarCast,wedge1,cwedge]
private theorem cc_eq_span (S : Submodule ℝ (EuclideanSpace ℝ ι)) : coordComplexify S = Submodule.span ℂ (Set.range (fun a : S => scalarCast a.val)) := by
  apply le_antisymm
  · apply coordComplexify_le.mpr
    intro a ha; exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩; exact scalarCast_mem.mpr a.property
theorem coordComplexify_succ {k : ℕ} (S : Submodule ℝ (Form k)) : coordComplexify (Submodule.span ℝ {η : Form (k+1) | ∃ (x : V) (a : Form k), a ∈ S ∧ η = wedge1 x a}) = csucc (coordComplexify S) := by
  classical
  let U := Submodule.span ℝ {η : Form (k+1) | ∃ (x : V) (a : Form k), a ∈ S ∧ η = wedge1 x a}
  apply le_antisymm
  · rw [coordComplexify_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,a,ha,rfl⟩,rfl⟩; rw [scalarCast_wedge]
    exact Submodule.mem_iSup_of_mem (scalarCast x) (Submodule.mem_map_of_mem (scalarCast_mem.mpr ha))
  · unfold csucc; apply iSup_le; intro z; rw [Submodule.map_le_iff_le_comap,cc_eq_span,Submodule.span_le]
    rintro _ ⟨a,rfl⟩; change cwedge z (scalarCast a.val) ∈ coordComplexify U
    obtain ⟨T,hT⟩ := split_linear (k:=k)
    have he := congrArg (fun w => T w (scalarCast a.val)) (scalarCast_decompose z)
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hT,hT,hT] at he
    rw [he,←scalarCast_wedge,←scalarCast_wedge]
    exact Submodule.add_mem _ (scalarCast_mem.mpr (Submodule.subset_span ⟨scalarRe z,a.val,a.property,rfl⟩)) (Submodule.smul_mem _ _ (scalarCast_mem.mpr (Submodule.subset_span ⟨scalarIm z,a.val,a.property,rfl⟩)))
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
private theorem ccRank {k} (S : Submodule ℝ (Form (k+1))) (x : V) : Module.finrank ℝ (S.mkQ.comp (wedge1 x)).range = cRank (coordComplexify S) (scalarCast x) := by
  classical
  exact coordComplexify_rank_mkQ S (wedge1 x) (cwedge (scalarCast x)) (scalarCast_wedge x)
theorem trScalarRanks (x : V) : Module.finrank ℝ (d1 x).range = cRank (coordComplexify spin12sp1Subspace) (scalarCast x) ∧ Module.finrank ℝ (d2 x).range = cRank (coordComplexify W3) (scalarCast x) ∧ Module.finrank ℝ (d3 x).range = cRank (coordComplexify W4) (scalarCast x) := by
  exact ⟨(rankP spin12sp1Subspace _).trans (ccRank _ _), (rankPD spin12sp1Subspace W3 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩)).trans (ccRank _ _), (rankPD W3 W4 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩)).trans (ccRank _ _)⟩
end
end E7Spin12Sp1InstantonComplex
