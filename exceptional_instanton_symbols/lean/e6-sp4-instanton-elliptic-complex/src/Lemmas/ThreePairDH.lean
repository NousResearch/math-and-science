import Lemmas.ThreePairBase
namespace E6Sp4InstantonComplex.ThreeRow
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option Elab.async false
open Lean Elab Command in
run_cmd do
  for n in [32:36] do
    let v := Syntax.mkNumLit (toString n)
    let id := mkIdent (Name.mkSimple ("pairPass" ++ toString n))
    elabCommand (← `(theorem $id : pairs $v = (row2 $v).map atom := by decide +kernel))
theorem pairFourthHi (i : Fin 4) : let g : G := ⟨32+i.val,by omega⟩; pairs g = (row2 g).map atom := by
  fin_cases i
  exact pairPass32
  exact pairPass33
  exact pairPass34
  exact pairPass35
end E6Sp4InstantonComplex.ThreeRow
