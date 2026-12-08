import Lemmas.OrbitModel

namespace F4InstantonComplex

theorem evalTrialityPoly_intertwines {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (q d : ℝ) (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] F)
    (f : E →ₗ[ℝ] F) (h : ∀ x, f (A x) = B (f x)) (x : E) :
    f (evalTrialityPoly q d A x) = evalTrialityPoly q d B (f x) := by
  simp only [evalTrialityPoly, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_add, map_sub, map_smul, h]

private theorem triality_scalar_one (q d μ : ℝ) :
    evalTrialityPoly q d (μ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) 1 = scalarTriality q d μ := by
  simp [evalTrialityPoly, scalarTriality, smul_eq_mul]
  ring

theorem evalTrialityPoly_apply_of_eigenvector {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q d μ : ℝ) (A : E →ₗ[ℝ] E) (x : E) (hx : A x = μ • x) :
    evalTrialityPoly q d A x = scalarTriality q d μ • x := by
  have h := evalTrialityPoly_intertwines q d (μ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) A
    (LinearMap.toSpanSingleton ℝ E x) (fun t => by simp [hx, smul_smul, mul_comm]) 1
  simpa only [triality_scalar_one, LinearMap.toSpanSingleton_apply, one_smul] using h.symm

private theorem exact_split {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (D : F →ₗ[ℝ] F) (c : ℝ) (hc : c ≠ 0)
    (hz : ∀ x, D (f x) = 0) (hs : ∀ x ∈ LinearMap.ker (LinearMap.adjoint f), D x = c • x) :
    LinearMap.ker D = LinearMap.range f ∧ LinearMap.ker (LinearMap.adjoint f) = LinearMap.range D := by
  have split (v : F) : ∃ a : E, ∃ z ∈ LinearMap.ker (LinearMap.adjoint f), f a + z = v := by
    have hv : v ∈ LinearMap.range f ⊔ (LinearMap.range f)ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨a, rfl⟩, z, hz', h⟩
    exact ⟨a, z, (LinearMap.orthogonal_range f) ▸ hz', h⟩
  constructor
  · apply le_antisymm
    · intro v hv
      obtain ⟨a, z, h, rfl⟩ := split v
      change D (f a + z) = 0 at hv
      rw [map_add, hz, zero_add, hs z h] at hv
      simp [(smul_eq_zero.mp hv).resolve_left hc]
    · rintro _ ⟨a, rfl⟩
      exact hz a
  · apply le_antisymm
    · intro v hv
      refine ⟨c⁻¹ • v, ?_⟩
      rw [map_smul, hs v hv, inv_smul_smul₀ hc]
    · rintro _ ⟨v, rfl⟩
      obtain ⟨a, z, h, rfl⟩ := split v
      rw [map_add, hz, zero_add, hs z h]
      exact Submodule.smul_mem _ c h

private theorem triality_middle {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (q d : ℝ) (f : E →ₗ[ℝ] F) (hc : scalarTriality q d 0 ≠ 0)
    (ha : ((LinearMap.adjoint f).comp f).comp (evalTrialityPoly q d ((LinearMap.adjoint f).comp f)) = 0) :
    LinearMap.ker (evalTrialityPoly q d (f.comp (LinearMap.adjoint f))) = LinearMap.range f ∧
    LinearMap.ker (LinearMap.adjoint f) = LinearMap.range (evalTrialityPoly q d (f.comp (LinearMap.adjoint f))) := by
  apply exact_split f _ _ hc
  · intro x
    rw [← evalTrialityPoly_intertwines q d ((LinearMap.adjoint f).comp f) (f.comp (LinearMap.adjoint f)) f (fun _ => rfl) x]
    apply LinearMap.mem_ker.mp
    rw [← LinearMap.ker_adjoint_comp_self f]
    exact LinearMap.congr_fun ha x
  · intro x hx
    apply evalTrialityPoly_apply_of_eigenvector
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero, zero_smul]

end F4InstantonComplex

theorem F4InstantonComplex.middle_exact (ξ : V) (hn : scalarTriality (‖ξ‖^2) (jdet (toAlbert ξ)) 0 ≠ 0) (ha : (L2 ξ).comp (evalTrialityPoly (‖ξ‖^2) (jdet (toAlbert ξ)) (L2 ξ)) = 0) : LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) := by
  exact triality_middle (‖ξ‖^2) (jdet (toAlbert ξ)) (d2 ξ) hn ha
