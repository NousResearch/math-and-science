import Lemmas.RotationRawColumns
import Lemmas.RotationTestsAll
namespace F4InstantonComplex
open RotCert
theorem rotation_table_nine (i : Fin 26) (hi : 2 ≤ i.val) (k : Fin 9) (j l : Unit ⊕ Fin 26) : let F := rotationOperator i (k.val:ℝ); liftOp F (cMul (certBasis j) (certBasis l)) = cMul (liftOp F (certBasis j)) (liftOp F (certBasis l)) := by
  let F := rotationOperator i k.val
  let T := Lft F
  have h : coordJordan.compr₂ T = (coordJordan.compl₂ T).comp T := by
    apply LinearMap.ext_on_range raw_span; intro n; apply LinearMap.ext_on_range raw_span; intro m
    exact raw_preserve ⟨i.val+1,by omega⟩ k F (columns_spec i hi k) (tests_all i hi k) n m
  exact DFunLike.congr_fun (DFunLike.congr_fun h (certBasis j)) (certBasis l)
end F4InstantonComplex
