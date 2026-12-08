import Lemmas.ThreePairBase
namespace E6Sp4InstantonComplex.ThreeRow
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option Elab.async false
open Lean Elab Command in
run_cmd do
  for n in [1:9] do
    let v := Syntax.mkNumLit (toString n)
    let id := mkIdent (Name.mkSimple ("pairPass" ++ toString n))
    elabCommand (← `(theorem $id : pairs $v = (row2 $v).map atom := by decide +kernel))
theorem pairFirst (i : Fin 9) : pairs (i.castLE (by decide)) = (row2 (i.castLE (by decide))).map atom := by
  fin_cases i
  exact pairZero
  exact pairPass1
  exact pairPass2
  exact pairPass3
  exact pairPass4
  exact pairPass5
  exact pairPass6
  exact pairPass7
  exact pairPass8
end E6Sp4InstantonComplex.ThreeRow
