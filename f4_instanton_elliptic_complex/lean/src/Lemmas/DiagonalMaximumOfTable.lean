import Lemmas.DiagonalOfRegularRotations
import Lemmas.RegularRotationOfProduct
import Lemmas.RotationNineSamples
namespace F4InstantonComplex
/-- The diagonalization conclusion with only the finite, frozen product certificate as input. -/
theorem diagonal_maximum_of_table
    (h : ∀ (i : Fin 26), 2 ≤ i.val → ∀ (k : Fin 9) (j l : Unit ⊕ Fin 26), let F := rotationOperator i (k.val : ℝ); liftOp F (cMul (certBasis j) (certBasis l)) = cMul (liftOp F (certBasis j)) (liftOp F (certBasis l)))
    (ξ : V) : ∃ (s t : ℝ) (g : V ≃ₗᵢ[ℝ] V), AlbertAction g ∧ g ξ = diagV s t :=
  diagonal_of_regular_rotations (fun i hi z => regular_rotation_of_product i hi z (rotation_product_of_nine i (h i hi) z)) ξ
end F4InstantonComplex
