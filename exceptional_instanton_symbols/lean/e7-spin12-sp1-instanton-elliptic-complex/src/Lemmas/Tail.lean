import Lemmas.Frozen
namespace E7Spin12Sp1InstantonComplex
theorem gram_tail (h : Forward) : (∀ x, LinearMap.adjoint (Gram3 x) = Gram3 x) ∧ ∀ x : V, x ≠ 0 → (d0 x).ker = ⊥ ∧ (d1 x).ker = (d0 x).range ∧ (d2 x).ker = (d1 x).range ∧ (Gram3 x).ker = (d2 x).range ∧ (LinearMap.adjoint (d2 x)).ker = (Gram3 x).range ∧ (LinearMap.adjoint (d1 x)).ker = (LinearMap.adjoint (d2 x)).range ∧ (LinearMap.adjoint (d0 x)).ker = (LinearMap.adjoint (d1 x)).range ∧ (LinearMap.adjoint (d0 x)).range = ⊤ := by
  have sa (x : V) : LinearMap.adjoint (Gram3 x) = Gram3 x := by simp only [Gram3, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  refine ⟨sa, ?_⟩
  intro x hx
  obtain ⟨h0,h1,h2,h3⟩ := h x hx
  have hG : (Gram3 x).ker = (d2 x).range := (LinearMap.ker_adjoint_comp_self (d3 x)).trans h3
  refine ⟨h0,h1,h2,hG,?_,?_,?_,?_⟩
  · rw [← LinearMap.orthogonal_range, ← hG, LinearMap.orthogonal_ker, sa]
  · rw [← LinearMap.orthogonal_range, ← h2, LinearMap.orthogonal_ker]
  · rw [← LinearMap.orthogonal_range, ← h1, LinearMap.orthogonal_ker]
  · rw [← LinearMap.orthogonal_ker, h0, Submodule.bot_orthogonal_eq_top]
end E7Spin12Sp1InstantonComplex
