import Lemmas.FrameTraces
import Lemmas.F4Projector
import Lemmas.FormDimensions
namespace F4InstantonComplex
theorem proj_trace {k} (S : Submodule ℝ (Form k)) : LinearMap.trace ℝ (Form k) (ambientProj S) = (Module.finrank ℝ S : ℝ) := by
  let P := (S.orthogonalProjectionOnto : Form k →ₗ[ℝ] S)
  have he : P.comp S.subtype = LinearMap.id := LinearMap.ext fun x => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  change LinearMap.trace ℝ (Form k) (S.subtype.comp P) = _
  rw [LinearMap.trace_comp_comm' P S.subtype,he,LinearMap.trace_id]
theorem degree_two_dimensions : Module.finrank ℝ f4Subspace = 52 ∧ Module.finrank ℝ Q2 = 273 := by
  have h := frame_traces.1
  rw [frame_two,map_smul,proj_trace,smul_eq_mul] at h
  have hh : (Module.finrank ℝ f4Subspace : ℝ) = 52 := by linarith
  have ha : Module.finrank ℝ f4Subspace = 52 := by exact_mod_cast hh
  have b := f4Subspace.finrank_add_finrank_orthogonal
  rw [form_dimensions,ha] at b
  change 52 + _ = 325 at b
  exact ⟨ha,show Module.finrank ℝ f4Subspaceᗮ = 273 by omega⟩
end F4InstantonComplex
