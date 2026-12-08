import Lemmas.Frozen
namespace E7Spin12Sp1InstantonComplex
open MvPolynomial
theorem coordinate_expansion {k : ℕ} (x : V) : wedge1 (k:=k) x = ∑ i, x i • wedge1 (EuclideanSpace.basisFun (Fin 64) ℝ i) := by
  obtain ⟨T, hT⟩ := wedge_linear (k := k)
  let b := EuclideanSpace.basisFun (Fin 64) ℝ
  have hx : ∑ i, x i • b i = x := b.sum_repr x
  have he := (congrArg T hx).symm
  simp only [map_sum, map_smul] at he
  simpa only [hT] using he
theorem quadratic_gram : IsHomogeneousPolySymbol 2 Gram3 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 64) ℝ
  have expand_d (x : V) (w : Q3) : d3 x w = ∑ i, x i • d3 (b i) w := by
    change Q4.orthogonalProjectionOnto (wedge1 x (w : Form 3)) = _
    rw [coordinate_expansion]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  intro u v
  let c (i j : Fin 64) := inner ℝ (d3 (b i) u) (d3 (b j) v)
  refine ⟨∑ i, ∑ j, C (c i j) * X i * X j, ?_, ?_⟩
  · apply IsHomogeneous.sum; intro i hi; apply IsHomogeneous.sum; intro j hj
    exact (isHomogeneous_C_mul_X (c i j) i).mul (isHomogeneous_X ℝ j)
  · intro x
    change inner ℝ ((LinearMap.adjoint (d3 x)) (d3 x u)) v = _
    rw [LinearMap.adjoint_inner_left, expand_d x u, expand_d x v, sum_inner]
    simp only [inner_sum, map_sum, map_mul, eval_C, eval_X]
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    calc
      _ = x i * inner ℝ (d3 (b i) u) (x j • d3 (b j) v) := real_inner_smul_left _ _ (x i)
      _ = x i * (x j * c i j) := congrArg (fun t : ℝ => x i * t) (real_inner_smul_right (d3 (b i) u) (d3 (b j) v) (x j))
      _ = _ := by ring
end E7Spin12Sp1InstantonComplex
