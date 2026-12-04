import Lemmas.RegularRotationOfProduct
import Lemmas.RotationOperatorProduct
namespace F4InstantonComplex
theorem regular_rotation_action (i : Fin 26) (hi : 2 ≤ i.val) (z : ℝ) : ∃ g ∈ orbitGroup, g regularH = regularCurve i z := regular_rotation_of_product i hi z (rotationOperator_product i hi z)
end F4InstantonComplex
