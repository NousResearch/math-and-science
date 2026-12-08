import Lemmas.FrozenTraceCubic
namespace E6InstantonComplex
set_option Elab.async false
theorem traceProjectionBound (x : V) (v : Form 1) : ‖e6u1Subspace.orthogonalProjectionOnto (wedge1 x v)‖^2 ≤ (7/27:ℝ)*‖x‖^2*‖v‖^2 := traceProjection_of_cubic frozenTraceCubic x v
end E6InstantonComplex
