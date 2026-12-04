import Lemmas.FormDimensions
namespace F4InstantonComplex
theorem complement_dimensions (hf : Module.finrank ℝ f4Subspace = 52) (hw : Module.finrank ℝ W3 = 1326) : Module.finrank ℝ Q2 = 273 ∧ Module.finrank ℝ Q3 = 1274 := by
  have a := f4Subspace.finrank_add_finrank_orthogonal
  have b := W3.finrank_add_finrank_orthogonal
  rw [hf,form_dimensions] at a
  rw [hw,form_dimensions] at b
  change 52 + _ = 325 at a
  change 1326 + _ = 2600 at b
  unfold Q2 Q3
  omega
end F4InstantonComplex
