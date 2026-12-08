import Lemmas.CubicRepKernel
import Lemmas.CubicOrbitTable
import Lean
open Lean Elab Tactic Meta
namespace E8So16InstantonComplex
private theorem mapConsC {α β} {f : α → β} {p : α} {ps : List α} {x : β} {xs : List β} (hx : f p = x) (hxs : ps.map f = xs) : (p::ps).map f = x::xs := by simp only [List.map_cons,hx,hxs]
private theorem coreC (d : Bool) (w : Weight 3) (ps : List (Col 1)) (X : List (Sparse.Row 2097152)) (s : List CRep.Key) (r : ℕ) (h1 : CRep.cols w = ps) (h2 : ps.map (CRep.genK d) = X) (h3 : Sparse.replay s X = some r) : (blockMatrix 1 d w).rank = r := by apply cubic_rep_kernel _ _ s; simp only [CRep.rowsK,h1,h2,h3]
private def promoteC (p : Expr) : MetaM Expr := do
  let t ← mkDecide p
  let h ← mkEqRefl (mkConst ``Bool.true)
  let inst := t.getAppArgs.back!
  mkAuxTheorem p (mkApp3 (mkConst ``of_decide_eq_true) p inst h)
private def proveC (d : Bool) (j : Fin 24) : MetaM Expr := do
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
  let mut piv : List CRep.Key := []
  let mut Y := X
  for _ in [:36] do
    let some (p@((i,_)::_)) := Y.find? (fun z => !z.isEmpty) | break
    Y := Y.map (Sparse.kill i p); piv := i::piv
  let s := piv.reverse; let r := s.length
  let hr ← promoteC (←mkEq (←mkAppM ``Sparse.replay #[toExpr s,toExpr X]) (toExpr (some r)))
  mkAppM ``coreC #[ed,ew,ec,toExpr X,toExpr s,toExpr r,hc,ht,hr]
elab "stagedC " d:num j:num : tactic => withMainContext do
  let h ← proveC (d.getNat == 1) (Fin.ofNat 24 j.getNat)
  closeMainGoalUsing `stagedC (fun _ _ => pure h)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem c3_central_deleted : (blockMatrix 1 true (c3Cases 1).w).rank = 27 := by stagedC 1 1
end E8So16InstantonComplex
