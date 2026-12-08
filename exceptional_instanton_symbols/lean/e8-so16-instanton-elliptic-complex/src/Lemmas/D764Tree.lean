import Lemmas.D764Dual
open Lean Elab Term Meta
namespace E8So16InstantonComplex.D764
open QuarticSparse RelLoss Sparse
inductive Tree | leaf | node (k : ℕ) (v : ℤ) (l r : Tree) deriving ToExpr
namespace Tree
def lookup (i : ℕ) : Tree → Option ℤ
| .leaf => none
| .node k v l r => if i=k then some v else if i<k then lookup i l else lookup i r
def items : Tree → List (ℕ × ℤ)
| .leaf => []
| .node k v l r => (k,v)::(l.items++r.items)
lemma mem {i v t} (h : lookup i t = some v) : (i,v) ∈ items t := by
  induction t with
  | leaf => contradiction
  | node k z l r il ir => rw [lookup] at h; split at h
                          · rename_i e; cases h; subst k; simp [items]
                          · split at h
                            · simp [items,il h]
                            · simp [items,ir h]
end Tree
private def mkT : ℕ → List (ℕ × ℤ) → Tree
| 0,_ => .leaf
| _+1,[] => .leaf
| n+1,l => let j := l.length/2; let p := l[j]!; .node p.1 p.2 (mkT n (l.take j)) (mkT n (l.drop (j+1)))
elab "d764tree" : term => return toExpr (mkT 10 tags)
def tree : Tree := d764tree
def get (i : Fin Size) : ℤ := (tree.lookup i.val).getD 0
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
private lemma complete : T.toList.all (fun z => tree.lookup z.1 == some z.2) := by decide +kernel
private lemma represented : tree.items.all (fun z => T.toList.contains z) := by decide +kernel
lemma get_eq (i : Fin Size) : get i = look T i := by
  have eq (z : ℤ) : tree.lookup i.val = some z ↔ T[i.val]? = some z := by
    constructor
    · intro h; exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.contains_iff_mem.mp (List.all_eq_true.mp represented _ (Tree.mem h)))
    · intro h; exact beq_iff_eq.mp (List.all_eq_true.mp complete _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
  unfold get look; rw [Std.TreeMap.getD_eq_getD_getElem?]; congr 1
  cases h : tree.lookup i.val with
  | some z => exact ((eq z).mp h).symm
  | none => cases hf : T[i.val]? with
            | none => rfl
            | some z => have h' := (eq z).mpr hf; rw [h] at h'; contradiction
private def heads := E.map Prod.fst
elab "d764heads" : term => return toExpr heads
def heads' : List RelLoss.Id := d764heads
private lemma head_ok : E.map Prod.fst = heads' := by decide +kernel
def quick (x : X) := decide (lnorm x ≤ 128) && x.all (fun z => keep z.1 || free.contains z.1 || heads'.contains z.1) && (dot get x == 0)
lemma quick_ok (x : X) (h : quick x) : valid free E x := valid_col x (by simpa only [quick,checkCol,head_ok,funext get_eq] using h)
end E8So16InstantonComplex.D764
