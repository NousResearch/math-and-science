import Lemmas.Expansion
namespace E6Su6Sp1InstantonComplex
open MvPolynomial

theorem quadratic_gram : IsHomogeneousPolySymbol 2 Gram3 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 40) ℝ
  have expand_d (x : V) (w : Q3) : d3 x w = ∑ i, x i • d3 (b i) w := by
    change Q4.orthogonalProjectionOnto (wedge1 x (w : Form 3)) = _
    rw [coordinate_expansion]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  intro u v
  let c (i j : Fin 40) := inner ℝ (d3 (b i) u) (d3 (b j) v)
  refine ⟨∑ i, ∑ j, C (c i j) * X i * X j, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i hi
    apply IsHomogeneous.sum
    intro j hj
    exact (isHomogeneous_C_mul_X (c i j) i).mul (isHomogeneous_X ℝ j)
  · intro x
    change inner ℝ ((LinearMap.adjoint (d3 x)) (d3 x u)) v = _
    rw [LinearMap.adjoint_inner_left, expand_d x u, expand_d x v, sum_inner]
    simp only [inner_sum, map_sum, map_mul, eval_C, eval_X]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    calc
      _ = x i * inner ℝ (d3 (b i) u) (x j • d3 (b j) v) := real_inner_smul_left _ _ (x i)
      _ = x i * (x j * c i j) := congrArg (fun t : ℝ => x i * t) (real_inner_smul_right (d3 (b i) u) (d3 (b j) v) (x j))
      _ = _ := by ring
end E6Su6Sp1InstantonComplex
