import Lemmas.FrozenForms
namespace Spin10InstantonComplex
private theorem proj_step {k : ℕ} (x : V) (w : Form k)
    (I : Submodule ℝ (Form (k+1))) (J : Submodule ℝ (Form (k+2)))
    (hw : wedge1 x (wedge1 x w) = 0)
    (hJ : ∀ u ∈ I, wedge1 x u ∈ J) :
    Jᗮ.orthogonalProjectionOnto (wedge1 x (Iᗮ.orthogonalProjectionOnto (wedge1 x w) : Form (k+1))) = 0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  apply J.le_orthogonal_orthogonal
  have hd : wedge1 x w - Iᗮ.starProjection (wedge1 x w) ∈ I := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Submodule.sub_starProjection_mem_orthogonal (K := Iᗮ) (wedge1 x w))
  have hm := hJ _ hd
  rw [map_sub, hw, zero_sub, J.neg_mem_iff] at hm
  exact hm

theorem projection_chain (h : ∀ {k : ℕ} (x : V) (w : Form k), wedge1 x (wedge1 x w) = 0) (x : V) : ChainAt x := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    change Q2.orthogonalProjectionOnto (wedge1 x (wedge1 x w)) = 0
    rw [h, map_zero]
  · rintro _ ⟨w, rfl⟩
    exact proj_step x w spin10u1Subspace W3 (h x w) (fun u hu => Submodule.subset_span ⟨x, u, hu, rfl⟩)
  · rintro _ ⟨w, rfl⟩
    exact proj_step x (w : Form 2) W3 W4 (h x _) (fun u hu => Submodule.subset_span ⟨x, u, hu, rfl⟩)
end Spin10InstantonComplex
