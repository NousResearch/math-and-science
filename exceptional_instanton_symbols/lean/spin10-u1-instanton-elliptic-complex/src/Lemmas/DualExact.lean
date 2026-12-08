import Lemmas.FrozenForms

namespace Spin10InstantonComplex

theorem dual_exact (x : V) : LinearMap.adjoint (middle x) = middle x ∧ (PrefixAt x → LinearMap.ker (middle x) = LinearMap.range (d2 x) ∧ LinearMap.ker (LinearMap.adjoint (d2 x)) = LinearMap.range (middle x) ∧ LinearMap.ker (LinearMap.adjoint (d1 x)) = LinearMap.range (LinearMap.adjoint (d2 x)) ∧ LinearMap.ker (LinearMap.adjoint (d0 x)) = LinearMap.range (LinearMap.adjoint (d1 x)) ∧ LinearMap.range (LinearMap.adjoint (d0 x)) = ⊤) := by
  have hs : LinearMap.adjoint (middle x) = middle x := by simp [middle]
  refine ⟨hs, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  have hm : LinearMap.ker (middle x) = LinearMap.range (d2 x) :=
    (LinearMap.ker_adjoint_comp_self (fourth x)).trans h3
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.orthogonal_range, ← hm, LinearMap.orthogonal_ker, hs]
  · rw [← LinearMap.orthogonal_range, ← h2, LinearMap.orthogonal_ker]
  · rw [← LinearMap.orthogonal_range, ← h1, LinearMap.orthogonal_ker]
  · rw [← LinearMap.orthogonal_ker, h0, Submodule.bot_orthogonal_eq_top]

end Spin10InstantonComplex
