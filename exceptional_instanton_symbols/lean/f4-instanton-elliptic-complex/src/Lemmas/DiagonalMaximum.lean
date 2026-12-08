import Lemmas.DiagonalOfRegularRotations
import Lemmas.RegularRotationAction
namespace F4InstantonComplex
theorem diagonal_maximum (ξ : V) : ∃ (s t : ℝ) (g : V ≃ₗᵢ[ℝ] V), AlbertAction g ∧ g ξ = diagV s t := diagonal_of_regular_rotations regular_rotation_action ξ
end F4InstantonComplex
