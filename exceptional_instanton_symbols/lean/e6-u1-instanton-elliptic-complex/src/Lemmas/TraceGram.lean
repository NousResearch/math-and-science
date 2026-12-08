import Lemmas.TraceProjectionBound
import Lemmas.TransverseWedgeNorm
namespace E6InstantonComplex
set_option Elab.async false
theorem gramGapOne (ξ : V) (v : Form 1) (hv : v ∈ (d0 ξ).rangeᗮ) : (20/27 : ℝ) * ‖ξ‖^2 * ‖v‖^2 ≤ ‖d1 ξ v‖^2 := by
  have he := Submodule.norm_sq_eq_add_norm_sq_projection (wedge1 ξ v) e6u1Subspace
  rw [transverseWedgeNorm ξ v hv] at he
  change _ ≤ ‖e6u1Subspaceᗮ.orthogonalProjectionOnto (wedge1 ξ v)‖^2
  linarith only [he,traceProjectionBound ξ v]
end E6InstantonComplex
