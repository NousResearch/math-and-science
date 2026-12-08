import Lemmas.LocalChartRows
import Lemmas.ChartWallExtension
import Lemmas.NilpotentChart
namespace E6InstantonComplex
theorem chartSyzygies (k : Fin 27) : ∃ P : Fin 2 → V → Module.End ℝ Q3, (∀ a, IsHomogeneousPolySymbol 7 (P a)) ∧ (∀ ξ a, (d2 ξ).range ≤ (P a ξ).ker) ∧ ∀ ξ, chartValue k ξ ≠ 0 → (⨅ a, (P a ξ).ker) ≤ (d2 ξ).range := by
  classical
  by_cases h : ∃ u, chartValue k u ≠ 0
  · obtain ⟨u,hu⟩ := h
    obtain ⟨K,hK,hloc⟩ := localChartRows k
    obtain ⟨P,hP,hker⟩ := realRowDescent K hK
    refine ⟨P,hP,?_,fun x hx => ((hker x).trans (hloc x hx)).le⟩
    intro x a
    apply chartWallExtension k u hu (P a) (hP a) _ x
    intro y hy
    rw [← hloc y hy, ← hker y]
    exact iInf_le _ a
  · refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro a u v; exact ⟨0,MvPolynomial.isHomogeneous_zero _ _ _,fun x => by simp⟩
    · intro x a; simp
    · intro x hx; exact (h ⟨x,hx⟩).elim
end E6InstantonComplex
