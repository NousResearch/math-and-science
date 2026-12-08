import Lemmas.Q4DeletedReplay
import Lemmas.Q4CheckpointRank
import Lemmas.Q4FastPackedRow
namespace E6Sp4InstantonComplex.Q4Replay.Lane
open Q4Checkpoint ThreeEC
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option Elab.async false
inductive Tree (α : Type) where
 | leaf
 | node (k : Nat) (v : α) (l r : Tree α)
 deriving Inhabited, Lean.ToExpr
def mkT {α : Type} [Inhabited α] (ar : Array (Nat × α)) (start : Nat) : Nat → Tree α
 | 0 => .leaf
 | n+1 => let m := n/2; let (k,v) := ar[start+m]!; .node k v (mkT ar start m) (mkT ar (start+m+1) (n-m))
termination_by n => n
def lookupT {α} (fallback : α) (k : Nat) : Tree α → α
 | .leaf => fallback
 | .node j v l r => if k < j then lookupT fallback k l else if j < k then lookupT fallback k r else v
abbrev Data := Tree Act × Tree Nat
def mkData (rs : List Row) : Data := Id.run do
  let mut t : Tab := ∅
  let mut vals : Array (Nat × Act) := #[]
  let mut keys : Std.TreeMap Nat Nat := ∅
  for r in rs do
    let a := (action (fun k => t[k]?) 1024 (addS 1 r [])).getD none
    if let some (k,_) := a then keys := keys.insert k vals.size
    vals := vals.push (vals.size,a)
    t := commit t a
  return (mkT vals 0 vals.size,mkT keys.toArray 0 keys.size)
def chk (d : Data) (p : Row × Nat) := rowCheck 1024 (fun k => lookupT 0 k d.2) (fun i => lookupT none i d.1) p.2 p.1
def count (d : Data) (n : Nat) := (List.range n).countP fun i => (lookupT none i d.1).isSome
theorem splitAll {α : Type} {xs : List α} {f : α → Bool} (k : Nat) (a : (xs.take k).all f = true) (b : (xs.drop k).all f = true) : xs.all f = true := by
  have h := List.take_append_drop k xs
  rw [← h,List.all_append,a,b]; rfl
attribute [local irreducible] fastRow q4FastPackedRow rank? chk bucket
theorem laneClose (b : Fin 64) (xs : List Q4Raw) (rs : List Row) (d : Data)
    (hx : bucket b = xs) (hr : xs.map (q4FastPackedRow true) = rs)
    (hc : rs.zipIdx.all (chk d) = true) (hn : count d rs.length = deletedRanks b) : deletedOK b := by
  unfold deletedOK
  have eqrow : fastRow true = q4FastPackedRow true := (funext (q4Fast_packed_eq true)).symm
  rw [hx,eqrow,hr]
  have he := rank_from_rows 1024 id (fun k => lookupT 0 k d.2) (fun i => lookupT none i d.1) rs (by
    intro i
    have hz : i.val < (rs.zipIdx 0).length := by simp
    have hp := List.all_eq_true.mp hc _ (List.getElem_mem hz)
    simpa only [List.getElem_zipIdx,Nat.zero_add,chk,id_eq] using hp)
  simpa only [List.map_id_fun,id_eq] using he.trans (congrArg some hn)
end E6Sp4InstantonComplex.Q4Replay.Lane
