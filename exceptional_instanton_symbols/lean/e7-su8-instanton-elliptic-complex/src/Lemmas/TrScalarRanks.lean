import Lemmas.TrScalar
namespace E7Su8InstantonComplex
noncomputable section
variable {ι κ : Type*}
theorem trComplexify_comap (S : Submodule ℝ (EuclideanSpace ℝ κ)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : ∀ a, trCast (f a) = g (trCast a)) : trComplexify (S.comap f) = (trComplexify S).comap g := by
  ext z
  have hz : g z = trCast (f (trRe z)) + Complex.I • trCast (f (trIm z)) := calc
    g z = g (trCast (trRe z) + Complex.I • trCast (trIm z)) := congrArg g (trCast_decompose z)
    _ = _ := by rw [map_add,map_smul,←h,←h]
  change (f (trRe z) ∈ S ∧ f (trIm z) ∈ S) ↔ (trRe (g z) ∈ S ∧ trIm (g z) ∈ S)
  rw [hz]
  have har (a b : EuclideanSpace ℝ κ) : trRe (trCast a + Complex.I • trCast b) = a := by ext i; simp [trRe,trCast,Complex.mul_re]
  have hai (a b : EuclideanSpace ℝ κ) : trIm (trCast a + Complex.I • trCast b) = b := by ext i; simp [trIm,trCast,Complex.mul_im]
  rw [har,hai]
theorem trComplexify_rank_mkQ [Fintype ι] [Fintype κ] (S : Submodule ℝ (EuclideanSpace ℝ κ)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : ∀ a, trCast (f a) = g (trCast a)) : Module.finrank ℝ (S.mkQ.comp f).range = Module.finrank ℂ ((trComplexify S).mkQ.comp g).range := by
  have hr := (S.mkQ.comp f).finrank_range_add_finrank_ker
  have hc := ((trComplexify S).mkQ.comp g).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at hr hc
  have he := trComplexify_finrank (S.comap f)
  rw [trComplexify_comap S f g h] at he
  have hd : Module.finrank ℝ (EuclideanSpace ℝ ι) = Module.finrank ℂ (ι → ℂ) := by simp
  omega
theorem trCast_wedge {k : ℕ} (x : V) (a : Form k) : trCast (wedge1 x a) = cwedge (trCast x) (trCast a) := by funext t; simp [trCast,wedge1,cwedge]
private theorem cc_eq_span (S : Submodule ℝ (EuclideanSpace ℝ ι)) : trComplexify S = Submodule.span ℂ (Set.range (fun a : S => trCast a.val)) := by
  apply le_antisymm
  · apply trComplexify_le.mpr
    intro a ha; exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩; exact trCast_mem.mpr a.property
theorem trComplexify_succ {k : ℕ} (S : Submodule ℝ (Form k)) : trComplexify (Submodule.span ℝ {η : Form (k+1) | ∃ (x : V) (a : Form k), a ∈ S ∧ η = wedge1 x a}) = csucc (trComplexify S) := by
  classical
  let U := Submodule.span ℝ {η : Form (k+1) | ∃ (x : V) (a : Form k), a ∈ S ∧ η = wedge1 x a}
  apply le_antisymm
  · rw [trComplexify_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,a,ha,rfl⟩,rfl⟩; rw [trCast_wedge]
    exact Submodule.mem_iSup_of_mem (trCast x) (Submodule.mem_map_of_mem (trCast_mem.mpr ha))
  · unfold csucc; apply iSup_le; intro z; rw [Submodule.map_le_iff_le_comap,cc_eq_span,Submodule.span_le]
    rintro _ ⟨a,rfl⟩; change cwedge z (trCast a.val) ∈ trComplexify U
    obtain ⟨T,hT⟩ := split_linear (k:=k)
    have he := congrArg (fun w => T w (trCast a.val)) (trCast_decompose z)
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hT,hT,hT] at he
    rw [he,←trCast_wedge,←trCast_wedge]
    exact Submodule.add_mem _ (trCast_mem.mpr (Submodule.subset_span ⟨trRe z,a.val,a.property,rfl⟩)) (Submodule.smul_mem _ _ (trCast_mem.mpr (Submodule.subset_span ⟨trIm z,a.val,a.property,rfl⟩)))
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
private theorem ccRank {k} (S : Submodule ℝ (Form (k+1))) (x : V) : Module.finrank ℝ (S.mkQ.comp (wedge1 x)).range = cRank (trComplexify S) (trCast x) := by
  classical
  exact trComplexify_rank_mkQ S (wedge1 x) (cwedge (trCast x)) (trCast_wedge x)
theorem trScalarRanks (x : V) : Module.finrank ℝ (d1 x).range = cRank (trComplexify su8Subspace) (trCast x) ∧ Module.finrank ℝ (d2 x).range = cRank (trComplexify W3) (trCast x) ∧ Module.finrank ℝ (d3 x).range = cRank (trComplexify W4) (trCast x) := by
  exact ⟨(rankP su8Subspace _).trans (ccRank _ _), (rankPD su8Subspace W3 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩)).trans (ccRank _ _), (rankPD W3 W4 _ (fun a ha => Submodule.subset_span ⟨x,a,ha,rfl⟩)).trans (ccRank _ _)⟩
end
end E7Su8InstantonComplex
