import Lemmas.CubicOrbitStages
import Lemmas.CubicRepPivots
open Lean Elab Tactic Meta
namespace E8So16InstantonComplex
open private mapConsC coreC promoteC from Lemmas.CubicOrbitStages
private def walkK {n} : List (Fin n) → List (Sparse.Row n) → Option (List (Sparse.Row n))
  | [],X => some X
  | i::s,X => (X.find? (fun p => Sparse.val p i != 0)).bind (fun p => walkK s (X.map (Sparse.kill i p)))
private lemma chunkK {n} (s t : List (Fin n)) (X Y : List (Sparse.Row n)) (r : Nat) (he : walkK s X = some Y) (ht : Sparse.replay t Y = some r) : Sparse.replay (s++t) X = some (r+s.length) := by
  induction s generalizing X with
  | nil => simp [walkK] at he; subst Y; exact ht
  | cons i s ih => cases h : X.find? (fun p => Sparse.val p i != 0) with
    | none => simp [walkK,h] at he
    | some p => simp only [walkK,h,Option.bind_some] at he; simp [Sparse.replay,h,ih _ he,Nat.add_assoc]
private def dataDecl (v : Expr) : MetaM Expr := do mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `c3numeric) v (compile := false)
private def normC (d : Bool) (j : Fin 24) : MetaM Expr := do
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
  let mut xs := []
  for p in ps.reverse do
    let x := CRep.genK d p
    let ex ← dataDecl (toExpr x)
    let hx ← promoteC (← mkEq (mkApp f (toExpr p)) ex)
    ht ← mkAppM ``mapConsC #[hx,ht]
    xs := ex::xs; X := x::X
  let rt ← inferType (toExpr ([] : Sparse.Row 2097152))
  let eX ← dataDecl (← mkListLit rt xs)
  let mut eY := eX
  let mut Y := X
  let mut rem := CRep.piv d j
  let mut stages := #[]
  for _ in [:10] do
    if rem.isEmpty then break
    let u := rem.take 6; rem := rem.drop 6
    let some Z := walkK u Y | throwError "pivot invalid"
    let ez ← dataDecl (toExpr Z)
    let hh ← promoteC (← mkEq (←mkAppM ``walkK #[toExpr u,eY]) (←mkAppM ``Option.some #[ez]))
    stages := stages.push (u,eY,ez,hh); Y := Z; eY := ez
  let mut tail : List CRep.Key := []
  let mut r := 0
  let mut hp ← promoteC (← mkEq (←mkAppM ``Sparse.replay #[toExpr tail,eY]) (toExpr (some r)))
  for (u,y,z,h) in stages.reverse do
    let proof ← mkAppM ``chunkK #[toExpr u,toExpr tail,y,z,toExpr r,h,hp]
    r := r+u.length; tail := u++tail
    hp ← mkAuxTheorem (←mkEq (←mkAppM ``Sparse.replay #[toExpr tail,y]) (toExpr (some r))) proof
  mkAppM ``coreC #[ed,ew,ec,eX,toExpr tail,toExpr r,hc,ht,hp]
elab "chunkPivotC " d:num j:num : tactic => withMainContext do
  let h ← normC (d.getNat == 1) (Fin.ofNat 24 j.getNat)
  closeMainGoalUsing `chunkPivotC (fun _ _ => pure h)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem c3_central_two : (blockMatrix 1 true (c3Cases 4).w).rank = 34 := by chunkPivotC 1 4
end E8So16InstantonComplex
