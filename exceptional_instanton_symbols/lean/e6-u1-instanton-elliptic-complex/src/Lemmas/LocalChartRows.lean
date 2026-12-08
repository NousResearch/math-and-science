import Lemmas.AlbertPencilData
namespace E6InstantonComplex
theorem localChartRows (k : Fin 27) : ∃ K : V → RowField, RowPoly 7 K ∧ ∀ x, chartValue k x ≠ 0 → (K x).ker = (d2 x).range := by
  obtain ⟨p⟩ := albertPencilData k
  exact rowsOfPencil p
end E6InstantonComplex
