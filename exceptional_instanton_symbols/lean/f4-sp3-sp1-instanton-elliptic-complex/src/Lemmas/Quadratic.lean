import Lemmas.Literal
namespace F4Sp3Sp1InstantonComplex
open MvPolynomial
noncomputable section

private def wedgeFixed3 (w : Form 3) : V →ₗ[ℝ] Form 4 where
  toFun x := wedge1 x w
  map_add' x y := by ext t; simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext t; simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem quadratic_gram : IsHomogeneousPolySymbol 2 Gram3 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 28) ℝ
  have expansion (x : V) : ∑ i, x i • b i = x := b.sum_repr x
  have expand_d (x : V) (w : Q3) : d3 x w = ∑ i, x i • d3 (b i) w := by
    let F : V →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp (wedgeFixed3 (w : Form 3))
    have hl := (congrArg F (expansion x)).symm
    simp only [map_sum, map_smul] at hl
    exact hl
  intro u v
  let c (i j : Fin 28) := inner ℝ (d3 (b i) u) (d3 (b j) v)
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
end
end F4Sp3Sp1InstantonComplex
