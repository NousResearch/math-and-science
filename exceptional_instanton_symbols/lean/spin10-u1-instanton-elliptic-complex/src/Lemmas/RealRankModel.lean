import Lemmas.FrozenForms
namespace Spin10InstantonComplex
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem projected_range_finrank (J : Submodule ℝ F) (A : E →ₗ[ℝ] F) : Module.finrank ℝ (LinearMap.range ((Jᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Jᗮ).comp A)) = Module.finrank ℝ ↥(J ⊔ A.range) - Module.finrank ℝ J := by
  let P : F →ₗ[ℝ] Jᗮ := Jᗮ.orthogonalProjectionOnto
  let U := A.range
  have h := (P.comp U.subtype).finrank_range_add_finrank_ker
  have hker : (P.comp U.subtype).ker = J.comap U.subtype := by rw [LinearMap.ker_comp]; congr 1; exact Submodule.ker_orthogonalProjectionOnto.trans J.orthogonal_orthogonal
  have hk := U.finrank_map_subtype_eq (J.comap U.subtype)
  rw [Submodule.map_comap_subtype] at hk
  rw [hker, LinearMap.range_comp, Submodule.range_subtype] at h
  have hm := J.finrank_sup_add_finrank_inf_eq U
  rw [inf_comm] at hk
  change Module.finrank ℝ (LinearMap.range (P.comp A)) = Module.finrank ℝ ↥(J ⊔ U) - Module.finrank ℝ J
  rw [LinearMap.range_comp]; change Module.finrank ℝ (U.map P) = _
  omega

theorem projected_orth_range (I : Submodule ℝ E) (J : Submodule ℝ F) (A : E →ₗ[ℝ] F) (h : ∀ u ∈ I, A u ∈ J) : LinearMap.range ((Jᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Jᗮ).comp (A.comp Iᗮ.subtype)) = LinearMap.range ((Jᗮ.orthogonalProjectionOnto : F →ₗ[ℝ] Jᗮ).comp A) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩; exact ⟨u.val,rfl⟩
  · rintro _ ⟨u,rfl⟩
    refine ⟨Iᗮ.orthogonalProjectionOnto u, ?_⟩
    have he := (Submodule.sub_starProjection_mem_orthogonal (K := Iᗮ) u)
    rw [I.orthogonal_orthogonal] at he
    have hz := Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Jᗮ) |>.mpr (J.le_orthogonal_orthogonal (h _ he))
    rw [map_sub,map_sub,sub_eq_zero] at hz
    exact hz.symm

def realIdeal : (k : ℕ) → Submodule ℝ (Form k)
  | 0 => ⊥
  | 1 => ⊥
  | 2 => spin10u1Subspace
  | 3 => W3
  | 4 => W4
  | _+5 => ⊥
def realGrow (k : ℕ) (x : V) := Module.finrank ℝ ↥(realIdeal (k+1) ⊔ (@wedge1 k x).range) - Module.finrank ℝ (realIdeal (k+1))
theorem rankAt_iff_realGrow (x : V) : RankAt x ↔ 1 ≤ realGrow 0 x ∧ 31 ≤ realGrow 1 x ∧ 419 ≤ realGrow 2 x ∧ 3101 ≤ realGrow 3 x := by
  have h₀ : realGrow 0 x = Module.finrank ℝ (d0 x).range := by change Module.finrank ℝ ↥((⊥ : Submodule ℝ (Form 1)) ⊔ (d0 x).range) - Module.finrank ℝ (⊥ : Submodule ℝ (Form 1)) = _; rw [bot_sup_eq]; simp
  have h₁ : Module.finrank ℝ (d1 x).range = realGrow 1 x := projected_range_finrank spin10u1Subspace _
  have h₂ : Module.finrank ℝ (d2 x).range = realGrow 2 x := by
    change Module.finrank ℝ (LinearMap.range ((W3ᗮ.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] W3ᗮ).comp ((wedge1 x).comp spin10u1Subspaceᗮ.subtype))) = _
    have hw (u : Form 2) (hu : u ∈ spin10u1Subspace) : wedge1 x u ∈ W3 := Submodule.subset_span ⟨x,u,hu,rfl⟩
    rw [projected_orth_range spin10u1Subspace W3 (wedge1 x) hw]
    exact projected_range_finrank W3 _
  have h₃ : Module.finrank ℝ (fourth x).range = realGrow 3 x := by
    change Module.finrank ℝ (LinearMap.range ((W4ᗮ.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] W4ᗮ).comp ((wedge1 x).comp W3ᗮ.subtype))) = _
    have hw (u : Form 3) (hu : u ∈ W3) : wedge1 x u ∈ W4 := Submodule.subset_span ⟨x,u,hu,rfl⟩
    rw [projected_orth_range W3 W4 (wedge1 x) hw]
    exact projected_range_finrank W4 _
  rw [RankAt,h₀,h₁,h₂,h₃]
end
end Spin10InstantonComplex
