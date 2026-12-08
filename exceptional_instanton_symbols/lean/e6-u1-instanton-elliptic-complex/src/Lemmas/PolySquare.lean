import Lemmas.Frozen

namespace E6InstantonComplex

theorem polySquare {ι : Type*} [Fintype ι] {d : ℕ}
    (P : ι → V → Module.End ℝ Q3) (hp : ∀ a, IsHomogeneousPolySymbol d (P a)) :
    IsHomogeneousPolySymbol (d+d) (fun ξ => ∑ a, (P a ξ).adjoint.comp (P a ξ)) := by
  classical
  intro u v
  let b := stdOrthonormalBasis ℝ Q3
  have entries (a : ι) (w : Q3) (i : Fin (Module.finrank ℝ Q3)) := hp a w (b i)
  choose p ph pe using entries
  refine ⟨∑ a, ∑ i, p a u i * p a v i, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro a _
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact (ph a u i).mul (ph a v i)
  · intro ξ
    simp only [LinearMap.sum_apply, sum_inner, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← b.sum_inner_mul_inner (P a ξ u) (P a ξ v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (P a ξ v) (b i), pe a u i ξ, pe a v i ξ]

end E6InstantonComplex
