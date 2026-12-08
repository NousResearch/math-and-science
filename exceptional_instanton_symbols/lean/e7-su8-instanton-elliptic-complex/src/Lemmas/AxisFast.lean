import Lemmas.AxisOrbit
open Lean Elab Tactic
namespace E7Su8InstantonComplex
private def AxisRows : List (List (Fin 70 × ℤ)) := by
  run_tac
    let rows := (List.finRange 63).map fun g => (List.finRange 70).map fun j => (AxisDest g j,AxisCoeff g j)
    closeMainGoal `row (toExpr rows)
def AxisFast (g : Fin 63) (j : Fin 70) : Fin 70 × ℤ := ((AxisRows.getD g.val []).getD j.val (0,0))
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem AxisFastOK : ∀ (g : Fin 63) (j : Fin 70), (AxisDest g j,AxisCoeff g j) = AxisFast g j := by
  intro g; fin_cases g <;> decide +kernel
end E7Su8InstantonComplex
