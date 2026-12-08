import Lemmas.StreamLiteralTree
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
elab "candidateBasis765 " k:num : term => do
  let some d := run (sequence.take k.getNat) ∅ | throwError "stream failed"
  let mut chunks := #[]
  for l in (rows d).toChunks 64 do
    let e ← mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `streamPivots) (toExpr l) (compile := true)
    chunks := chunks.push e
  let typ ← inferType (toExpr ([] : List (Row 816)))
  mkAppM ``List.flatten #[← mkListLit typ chunks.toList]
def buildBasis {n} (l : List (Row n)) : Table n := l.foldl (fun d r => match r with | [] => d | (i,_)::_ => d.insert i.val r) ∅
def slice (a b : ℕ) := (sequence.drop a).take b
def checkpoint {n} (b : List (Row n)) (l : List (Row n)) := (run l (buildBasis b)).map rows
lemma checkpoint_space {n} (b b' l : List (Row n)) (h : checkpoint b l = some b') (hb : rows (buildBasis b) = b) (S : Submodule ℂ (Fin n → ℂ)) : space b' ≤ S ↔ space l ≤ S ∧ space b ≤ S := by
  cases he : run l (buildBasis b) with
  | none => simp [checkpoint,he] at h
  | some d => simp [checkpoint,he] at h; subst b'; simpa only [hb] using sub_run _ _ _ he S

def basis0 : List (Row 816) := []
def basis256 : List (Row 816) := candidateBasis765 256
theorem check256 : checkpoint basis0 (slice 0 256) = some basis256 := by decide +kernel
lemma block {n} (b b' : List (Row n)) (l : List (Row n)) (a k : ℕ) (h : checkpoint b ((l.drop a).take k) = some b') (hb : rows (buildBasis b) = b) (h0 : space (l.take a) = space b) : space (l.take (a+k)) = space b' := by
  have pieces : l.take (a+k) = l.take a ++ (l.drop a).take k := by rw [List.take_add]
  have hs (S : Submodule ℂ (Fin n → ℂ)) : space (l.take (a+k)) ≤ S ↔ space b' ≤ S := by rw [pieces,checkpoint_space _ _ _ h hb,← h0]; simp [space_le,or_imp,forall_and,and_comm]
  exact le_antisymm ((hs _).mpr le_rfl) ((hs _).mp le_rfl)
lemma span256 : space (sequence.take 256) = space basis256 := block basis0 basis256 sequence 0 256 check256 rfl rfl
end E8So16InstantonComplex.Stream
