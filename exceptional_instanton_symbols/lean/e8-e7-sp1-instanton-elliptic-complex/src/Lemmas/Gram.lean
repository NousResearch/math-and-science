import Lemmas.Model
namespace E8E7Sp1InstantonComplex

theorem gram_polynomial (hl : SymbolLinear) : IsHomogeneousPolySymbol 2 gram3 := by
  classical
  obtain ⟨_, _, L, _, _, hL⟩ := hl
  let e := EuclideanSpace.basisFun (Fin 112) ℝ
  have expand (x : V) (w : Q3) : d3 x w = ∑ i, x i • L (e i) w := by
    calc
      d3 x w = L x w := by rw [hL]
      _ = L (∑ i, x i • e i) w := congrArg (fun z : V => L z w) (e.sum_repr x).symm
      _ = _ := by simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have pair (b c : ℝ) (s t : Q4) : inner ℝ (b • s) (c • t) = inner ℝ s t * b * c := by
    calc
      _ = b * inner ℝ s (c • t) := real_inner_smul_left s (c • t) b
      _ = b * (c * inner ℝ s t) := congrArg (b * ·) (real_inner_smul_right s t c)
      _ = _ := by ring
  intro u v
  let a (i j : Fin 112) : ℝ := inner ℝ (L (e i) u) (L (e j) v)
  refine ⟨∑ i, ∑ j, MvPolynomial.C (a i j) * MvPolynomial.X i * MvPolynomial.X j, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.isHomogeneous_C_mul_X (a i j) i).mul (MvPolynomial.isHomogeneous_X ℝ j)
  · intro x
    rw [gram3, LinearMap.comp_apply, LinearMap.adjoint_inner_left, expand x u, expand x v,
      sum_inner]
    simp only [inner_sum, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pair (x i) (x j) (L (e i) u) (L (e j) v)
end E8E7Sp1InstantonComplex
