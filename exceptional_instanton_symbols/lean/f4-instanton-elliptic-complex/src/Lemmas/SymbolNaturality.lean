import Lemmas.ExteriorIsometries
namespace F4InstantonComplex
noncomputable section
section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
private def restrictIso (e : E ≃ₗᵢ[ℝ] E) (U : Submodule ℝ E)
    (h : U.map e.toLinearEquiv.toLinearMap = U) : U ≃ₗᵢ[ℝ] U :=
  (LinearIsometryEquiv.submoduleMap U e).trans (LinearIsometryEquiv.ofEq _ _ h)
private theorem restrict_coe (e : E ≃ₗᵢ[ℝ] E) (U : Submodule ℝ E)
    (h : U.map e.toLinearEquiv.toLinearMap = U) (x : U) :
    ↑(restrictIso e U h x) = e (x : E) := rfl
private theorem restrict_proj (e : E ≃ₗᵢ[ℝ] E) (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (h : U.map e.toLinearEquiv.toLinearMap = U) (x : E) :
    restrictIso e U h (U.orthogonalProjectionOnto x) = U.orthogonalProjectionOnto (e x) := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := (restrictIso e U h).surjective v
  rw [(restrictIso e U h).inner_map_map, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, restrict_coe, e.inner_map_map]
private theorem rank_square (a : E ≃ₗᵢ[ℝ] E) (b : F ≃ₗᵢ[ℝ] F)
    (f f' : E →ₗ[ℝ] F) (h : ∀ x, b (f x) = f' (a x)) :
    Module.finrank ℝ (LinearMap.range f') = Module.finrank ℝ (LinearMap.range f) := by
  have hm : (LinearMap.range f).map b.toLinearEquiv.toLinearMap = LinearMap.range f' := by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨a x,(h x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := a.surjective x
      exact ⟨f y,⟨y,rfl⟩,h y⟩
  exact (b.toLinearEquiv.ofSubmodules _ _ hm).finrank_eq.symm
end

theorem symbol_naturality (g : V ≃ₗᵢ[ℝ] V) (hg : AlbertAction g) (ξ : V) :
    fiberFacts (g ξ) ↔ fiberFacts ξ := by
  obtain ⟨e,he,hf⟩ := exterior_naturality g hg
  obtain ⟨a,ha,_,_,_,had⟩ := hg
  have hd : jdet (toAlbert (g ξ)) = jdet (toAlbert ξ) := by rw [← ha,had]
  have hfmap : f4Subspace.map (e 2).toLinearEquiv.toLinearMap = f4Subspace := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (hf y).2 hy
    · obtain ⟨y,rfl⟩ := (e 2).surjective z
      exact fun h => ⟨y,(hf y).1 h,rfl⟩
  have hwmap : W3.map (e 3).toLinearEquiv.toLinearMap = W3 := by
    unfold W3; rw [Submodule.map_span]; congr 1
    ext z
    constructor
    · rintro ⟨_,⟨v,w,hw,rfl⟩,rfl⟩
      exact ⟨g v,e 2 w,(hf _).2 hw,he 2 v w⟩
    · rintro ⟨v,w,hw,rfl⟩
      obtain ⟨u,rfl⟩ := g.surjective v
      obtain ⟨y,rfl⟩ := (e 2).surjective w
      exact ⟨wedge1 u y,⟨u,y,(hf y).1 hw,rfl⟩,he 2 u y⟩
  have h2 : Q2.map (e 2).toLinearEquiv.toLinearMap = Q2 := by rw [Q2,Submodule.map_orthogonal_equiv,hfmap]
  have h3 : Q3.map (e 3).toLinearEquiv.toLinearMap = Q3 := by rw [Q3,Submodule.map_orthogonal_equiv,hwmap]
  let b := restrictIso (e 2) Q2 h2
  let c := restrictIso (e 3) Q3 h3
  have h1 (x : Form 1) : b (d1 ξ x) = d1 (g ξ) (e 1 x) := by
    change restrictIso _ _ _ (Q2.orthogonalProjectionOnto _) = Q2.orthogonalProjectionOnto _
    rw [restrict_proj,he 1 ξ x]
  have hD (x : Q2) : c (d2 ξ x) = d2 (g ξ) (b x) := by
    change restrictIso _ _ _ (Q3.orthogonalProjectionOnto (wedge1 ξ (x : Form 2))) = Q3.orthogonalProjectionOnto (wedge1 (g ξ) (↑(b x) : Form 2))
    rw [restrict_proj,he 2 ξ (x : Form 2)]; rfl
  have hL (x : Q2) : b (L2 ξ x) = L2 (g ξ) (b x) := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨y,rfl⟩ := b.surjective v
    rw [b.inner_map_map]
    change inner ℝ ((d2 ξ).adjoint (d2 ξ x)) y = inner ℝ ((d2 (g ξ)).adjoint (d2 (g ξ) (b x))) (b y)
    rw [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left,← hD,← hD,c.inner_map_map]
  have hv (μ : ℝ) : IsValue (g ξ) μ ↔ IsValue ξ μ := by
    constructor
    · rintro ⟨z,hz,hμ⟩
      obtain ⟨x,rfl⟩ := b.surjective z
      refine ⟨x,fun hx => hz (by rw [hx,map_zero]),b.injective ?_⟩
      rw [hL,hμ,map_smul]
    · rintro ⟨x,hx,hμ⟩
      exact ⟨b x,fun h => hx (b.map_eq_zero_iff.mp h),by rw [← hL,hμ,map_smul]⟩
  have r1 := rank_square (e 1) b _ _ h1
  have r2 := rank_square b c _ _ hD
  have hn : g ξ ≠ 0 ↔ ξ ≠ 0 := not_congr g.map_eq_zero_iff
  simp only [fiberFacts, hn, g.norm_map, hd, r1, r2, hv]
end
end F4InstantonComplex
