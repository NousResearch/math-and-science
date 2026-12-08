import Lemmas.FrozenForms
namespace Spin10InstantonComplex
theorem complement_dimensions (h₂ : Module.finrank ℝ spin10u1Subspace = 46) (hs : Module.finrank ℝ W3_spin10 = 1440) (h₃ : Module.finrank ℝ W3 = 1440) (ha : Module.finrank ℝ (Form 2) = 496) (hb : Module.finrank ℝ (Form 3) = 4960) : Module.finrank ℝ Q2 = 450 ∧ W3_spin10 = W3 ∧ Module.finrank ℝ Q3 = 3520 := by
  have p := spin10u1Subspace.finrank_add_finrank_orthogonal
  have q := W3.finrank_add_finrank_orthogonal
  refine ⟨?_, Submodule.eq_of_le_of_finrank_le ?_ (by omega), ?_⟩
  · unfold Q2; omega
  · apply Submodule.span_le.mpr
    rintro v ⟨x,w,hw,rfl⟩
    exact Submodule.subset_span ⟨x,w,(show spin10Subspace ≤ spin10u1Subspace from le_sup_left) hw,rfl⟩
  · unfold Q3; omega
end Spin10InstantonComplex
