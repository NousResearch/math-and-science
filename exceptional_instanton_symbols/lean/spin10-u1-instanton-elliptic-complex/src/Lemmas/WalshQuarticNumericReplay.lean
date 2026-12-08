import Lemmas.WalshQuarticNumericFast
namespace Spin10InstantonComplex.WQ
open SparseRank
abbrev OpCode := Nat × Nat
def replay : List OpCode → List ZCol → Nat × List ZCol
 | [],xs => (0,xs)
 | s::ss,xs => let (k,y) := applyOp s xs; let (l,z) := replay ss y; (k+l,z)
theorem replay_ok (ops : List OpCode) (xs : List ZCol) : zrank xs = (replay ops xs).1 + zrank (replay ops xs).2 := by
 induction ops generalizing xs with
 | nil => simp [replay]
 | cons s ss ih => have h := op_ok s xs; have h' := ih (applyOp s xs).2; simp only [replay]; omega
def guess (xs : List ZCol) := Id.run do
 let mut xs := xs
 let mut out : List OpCode := []
 for _ in [:xs.length] do
  let ds := (xs.flatMap fun x => x.map Prod.fst).foldl (fun (t : Std.TreeMap Nat Nat) j => t.alter j (fun n => some (n.getD 0 + 1))) {}
  let opts : List (Nat × Nat × Nat) := xs.zipIdx.flatMap fun (x,j) => x.map fun (p,z) => (x.length*ds.getD p 0*10 + min 9 z.natAbs,j,p)
  if let some (_,j,p) := (opts.mergeSort (fun a b => a.1 ≤ b.1)).head? then
   out := (j,p)::out; xs := (applyOp (j,p) xs).2
  else break
 return out.reverse
def sortC (c : C) := c.insertionSort fun x y => x.1 ≤ y.1
theorem sort_coord (c : C) (k : Nat) : vr (sortC c) k = vr c k := by
 have aux (x : C) : vr x k = (x.map (fun t => if k=t.1 then t.2 else 0)).sum := by
  change coord k x = _; induction x with | nil => rfl | cons p xs ih => rcases p with ⟨i,z⟩; simp [coord,ih]
 rw [aux,aux]; exact ((List.perm_insertionSort _ _).map _).sum_eq
theorem rank_sort (xs : List C) : rank (xs.map sortC) = rank xs := by
 have h : span ℚ (xs.map sortC) = span ℚ xs := by
  apply le_antisymm <;> apply (span_le_iff ℚ).mpr <;> intro x hx
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; rw [show value ℚ (sortC y) = value ℚ y from funext (sort_coord y)]; exact mem_span ℚ hy
  · have H := mem_span ℚ (List.mem_map_of_mem (f:=sortC) hx); rwa [show value ℚ (sortC x) = value ℚ x from funext (sort_coord x)] at H
 rw [← rank_sound_keys ℚ,← rank_sound_keys ℚ,h]
end Spin10InstantonComplex.WQ
