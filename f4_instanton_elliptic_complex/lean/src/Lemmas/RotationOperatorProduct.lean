import Lemmas.RotationNineSamples
import Lemmas.RotationFiniteTable
namespace F4InstantonComplex
theorem rotationOperator_product (i : Fin 26) (hi : 2 ≤ i.val) (z : ℝ) (p q : AC) : liftOp (rotationOperator i z) (cMul p q) = cMul (liftOp (rotationOperator i z) p) (liftOp (rotationOperator i z) q) := rotation_product_of_nine i (rotation_table_nine i hi) z p q
end F4InstantonComplex
