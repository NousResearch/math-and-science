import Lemmas.Frozen
namespace E6Su6Sp1InstantonComplex

theorem coordinate_expansion {k : ℕ} (x : V) : wedge1 (k:=k) x = ∑ i, x i • wedge1 (EuclideanSpace.basisFun (Fin 40) ℝ i) := by
  obtain ⟨T, hT⟩ := wedge_linear (k := k)
  let b := EuclideanSpace.basisFun (Fin 40) ℝ
  have hx : ∑ i, x i • b i = x := b.sum_repr x
  have he := (congrArg T hx).symm
  simp only [map_sum, map_smul] at he
  simpa only [hT] using he
end E6Su6Sp1InstantonComplex
