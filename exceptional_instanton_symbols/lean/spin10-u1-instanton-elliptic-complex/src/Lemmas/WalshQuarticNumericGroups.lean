import Lemmas.WalshSparseColumns
namespace Spin10InstantonComplex.WQ
inductive PairTree where
 | empty
 | node (k : Nat) (v : List Nat) (l r : PairTree)
 deriving DecidableEq, Inhabited, Lean.ToExpr
def ins (k v : Nat) : PairTree → PairTree
 | .empty => .node k [v] .empty .empty
 | .node i vs l r => if k = i then .node i (v::vs) l r else if k < i then .node i vs (ins k v l) r else .node i vs l (ins k v r)
def get (k : Nat) : PairTree → List Nat
 | .empty => []
 | .node i vs l r => if k = i then vs else if k < i then get k l else get k r
theorem get_ins (k k' v : Nat) (t : PairTree) : get k' (ins k v t) = if k=k' then v::get k' t else get k' t := by
 induction t with
 | empty => by_cases h : k=k' <;> simp [h,ins,get,Ne.symm]
 | node i vs l r il ir =>
   by_cases e : k = i <;> by_cases e' : k' = i <;> by_cases lt : k < i <;> by_cases lt' : k' < i <;> by_cases eq : k = k' <;> first | exfalso; omega | simp only [ins,e,e',lt,lt',eq,↓reduceIte,get,il,ir] <;> first | subst k; simpa using il | subst k; simpa using ir | split_ifs <;> first | rfl | omega
abbrev slot := Fin 32
def pairs := ((List.finRange 32) ×ˢ (List.finRange 32)).filter fun (a,b) => decide (a < b)
def wt (p : slot × slot) := weightSlot p.1 + weightSlot p.2
def enc (p : slot × slot) := 32*p.1.val + p.2.val
def dec (n : Nat) : slot × slot := (Fin.ofNat 32 (n/32),Fin.ofNat 32 n)
theorem dec_enc (p : slot × slot) : dec (enc p) = p := by rcases p with ⟨a,b⟩; apply Prod.ext <;> apply Fin.ext <;> simp [dec,enc,Fin.ofNat] <;> omega
def mkTable (ps : List (slot × slot)) := ps.foldr (fun p t => ins (wt p) (enc p) t) .empty
def pt : PairTree := eval% mkTable pairs
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem pt_ok : pt = mkTable pairs := by decide +kernel
theorem get_spec (k : Nat) (ps : List (slot × slot)) : (get k (mkTable ps)).map dec = ps.filter (fun p => decide (wt p = k)) := by
 induction ps with
 | nil => rfl
 | cons p ps ih => change (get k (ins (wt p) (enc p) (mkTable ps))).map dec = _; rw [get_ins]; by_cases h : wt p = k <;> simp [h,ih,dec_enc]
def weights : List (Nat × Nat) := eval% (dGens.map weightBase).zipIdx
theorem weights_ok : weights = (dGens.map weightBase).zipIdx := by decide +kernel
def groups (w : Nat) : List (tailIdx 2) := weights.flatMap fun (v,j) => if v ≤ w then ((get (w-v) pt).map dec).map fun (a,b) => (a,b,dGens[j]!) else []
open SparseRank
def mask (s : WKey) : Nat := ∑ x ∈ s, 2^x.val
theorem mask_inj : Function.Injective mask := by intro s t h; apply Finset.map_injective Fin.valEmbedding; apply Finset.geomSum_injective (by decide : 2 ≤ 2); simpa [Finset.sum_map,mask] using h
def col (d : Bool) (g : tailIdx 2) : Col Nat := (wSparse 2 g).filterMap fun (s,x) => if d && decide (0 ∈ s) then none else some (mask s,x)
def rp (w : Nat) := ((rank ((groups w).map (col false))), (rank ((groups w).map (col true))))
end Spin10InstantonComplex.WQ
