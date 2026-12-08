import Lemmas.CubicOrbitStages
import Lemmas.CubicRepPivots
open Lean Elab Tactic Meta
namespace E8So16InstantonComplex
open private mapConsC coreC promoteC from Lemmas.CubicOrbitStages
private def mkMatC (d : Bool) (j : Fin 24) : MetaM Expr := do
  let ed := toExpr d
  let ew ← mkAppM ``C3Case.w #[←mkAppM ``c3Cases #[toExpr j]]
  let cols ← mkAppM ``CRep.cols #[ew]
  let ps := CRep.cols (c3Cases j).w
  let ec := toExpr ps
  let hc ← promoteC (← mkEq cols ec)
  let f ← mkAppM ``CRep.genK #[ed]
  let mut X : List (Sparse.Row 2097152) := []
  let nilMap ← mkAppM ``List.map #[f,toExpr ([] : List (Fin 128 × Fin 120))]
  let mut ht := mkExpectedPropHint (←mkEqRefl (toExpr X)) (←mkEq nilMap (toExpr X))
  for p in ps.reverse do
    let x := CRep.genK d p
    let hx ← promoteC (← mkEq (mkApp f (toExpr p)) (toExpr x))
    ht ← mkAppM ``mapConsC #[hx,ht]
    X := x::X
  let s := CRep.piv d j; let r := s.length
  let hr ← promoteC (←mkEq (←mkAppM ``Sparse.replay #[toExpr s,toExpr X]) (toExpr (some r)))
  mkAppM ``coreC #[ed,ew,ec,toExpr X,toExpr s,toExpr r,hc,ht,hr]
elab "stagedPivotC " d:num j:num : tactic => withMainContext do
  let h ← mkMatC (d.getNat == 1) (Fin.ofNat 24 j.getNat)
  closeMainGoalUsing `stagedPivotC (fun _ _ => pure h)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem c3_central_full : (blockMatrix 1 false (c3Cases 1).w).rank = 35 := by stagedPivotC 0 1
end E8So16InstantonComplex
