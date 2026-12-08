import Lemmas.Model
import Lemmas.WedgeSquare

namespace E8So16InstantonComplex

private theorem descent {k : ℕ} (A : Submodule ℝ (Form k)) (B : Submodule ℝ (Form (k+1)))
    (f : Form k →ₗ[ℝ] Form (k+1)) (h : ∀ a ∈ A, f a ∈ B) (z : Form k) (hz : f z = 0) :
    Bᗮ.orthogonalProjectionOnto (f (Aᗮ.orthogonalProjectionOnto z)) = 0 := by
  have ha : z - (Aᗮ.orthogonalProjectionOnto z : Form k) ∈ A := by
    simpa only [Submodule.orthogonal_orthogonal, Submodule.starProjection_apply] using
      (Aᗮ.sub_starProjection_mem_orthogonal z)
  have hb := h _ ha
  rw [map_sub, hz, zero_sub, Submodule.neg_mem_iff] at hb
  exact Bᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (B.le_orthogonal_orthogonal hb)

theorem projected_complex (hs : ∀ (k : ℕ) (x : V) (u : Form k), wedge1 x (wedge1 x u) = 0) : ComplexInclusions := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    change Q2.orthogonalProjectionOnto (wedge1 x (wedge1 x u)) = 0
    rw [hs, map_zero]
  · rintro _ ⟨u, rfl⟩
    apply descent so16Subspace W3 (wedge1 x) _ _ (hs _ x u)
    intro a ha
    exact Submodule.subset_span ⟨x, a, ha, rfl⟩
  · rintro _ ⟨u, rfl⟩
    apply descent W3 W4 (wedge1 x) _ _ (hs _ x (u : Form 2))
    intro a ha
    exact Submodule.subset_span ⟨x, a, ha, rfl⟩

end E8So16InstantonComplex
