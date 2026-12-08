import Lemmas.ThreePairBase
namespace E6Sp4InstantonComplex.ThreeRow
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option Elab.async false
open Lean Elab Command in
run_cmd do
  for n in [9:18] do
    let v := Syntax.mkNumLit (toString n)
    let id := mkIdent (Name.mkSimple ("pairPass" ++ toString n))
    elabCommand (← `(theorem $id : pairs $v = (row2 $v).map atom := by decide +kernel))
theorem pairSecond (i : Fin 9) : let g : G := ⟨9+i.val,by omega⟩; pairs g = (row2 g).map atom := by
  fin_cases i
  exact pairPass9
  exact pairPass10
  exact pairPass11
  exact pairPass12
  exact pairPass13
  exact pairPass14
  exact pairPass15
  exact pairPass16
  exact pairPass17
end E6Sp4InstantonComplex.ThreeRow
