import Lemmas.DegreeTwoDimensions
import Lemmas.WedgeFrameProjector
namespace F4InstantonComplex
theorem ideal_dimensions : Module.finrank ℝ f4Subspace = 52 ∧ Module.finrank ℝ W3 = 1326 := by
  refine ⟨degree_two_dimensions.1, ?_⟩
  have h := frame_traces.2
  rw [frame_three,map_smul,proj_trace,smul_eq_mul] at h
  have h' : (Module.finrank ℝ W3 : ℝ) = 1326 := by linarith
  exact_mod_cast h'
end F4InstantonComplex
