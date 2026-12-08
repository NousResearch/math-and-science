import Lemmas.Frozen
namespace E6Su6Sp1InstantonComplex
theorem gram_tail (h : Forward) : (∀ x, LinearMap.adjoint (Gram3 x) = Gram3 x) ∧ ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (Gram3 x) = LinearMap.range (d2 x) ∧ LinearMap.ker (LinearMap.adjoint (d2 x)) = LinearMap.range (Gram3 x) ∧ LinearMap.ker (LinearMap.adjoint (d1 x)) = LinearMap.range (LinearMap.adjoint (d2 x)) ∧ LinearMap.ker (LinearMap.adjoint (d0 x)) = LinearMap.range (LinearMap.adjoint (d1 x)) ∧ LinearMap.range (LinearMap.adjoint (d0 x)) = ⊤ := by
  have sa (x : V) : LinearMap.adjoint (Gram3 x) = Gram3 x := by
    simp only [Gram3, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  refine ⟨sa, ?_⟩
  intro x hx
  obtain ⟨h0,h1,h2,h3⟩ := h x hx
  have hG : LinearMap.ker (Gram3 x) = LinearMap.range (d2 x) := (LinearMap.ker_adjoint_comp_self (d3 x)).trans h3
  refine ⟨h0, h1, h2, hG, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.orthogonal_range, ← hG, LinearMap.orthogonal_ker, sa]
  · rw [← LinearMap.orthogonal_range, ← h2, LinearMap.orthogonal_ker]
  · rw [← LinearMap.orthogonal_range, ← h1, LinearMap.orthogonal_ker]
  · rw [← LinearMap.orthogonal_ker, h0, Submodule.bot_orthogonal_eq_top]
end E6Su6Sp1InstantonComplex
