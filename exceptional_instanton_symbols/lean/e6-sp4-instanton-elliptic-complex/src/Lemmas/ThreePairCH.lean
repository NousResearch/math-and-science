import Lemmas.ThreePairBase
namespace E6Sp4InstantonComplex.ThreeRow
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option Elab.async false
open Lean Elab Command in
run_cmd do
  for n in [23:27] do
    let v := Syntax.mkNumLit (toString n)
    let id := mkIdent (Name.mkSimple ("pairPass" ++ toString n))
    elabCommand (← `(theorem $id : pairs $v = (row2 $v).map atom := by decide +kernel))
theorem pairThirdHi (i : Fin 4) : let g : G := ⟨23+i.val,by omega⟩; pairs g = (row2 g).map atom := by
  fin_cases i
  exact pairPass23
  exact pairPass24
  exact pairPass25
  exact pairPass26
end E6Sp4InstantonComplex.ThreeRow
