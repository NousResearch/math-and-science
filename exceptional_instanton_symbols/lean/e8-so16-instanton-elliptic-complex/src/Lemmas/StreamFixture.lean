import Lemmas.StreamTree765
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
elab "candidateSeq" : term => do
  let rs := priority (tree.items.map Prod.snd)
  let mut chunks := #[]
  for l in rs.toChunks 96 do
    let e ← mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `streamRows) (toExpr l) (compile := true)
    chunks := chunks.push e
  let typ ← inferType (toExpr ([] : List (Row 816)))
  mkAppM ``List.flatten #[← mkListLit typ chunks.toList]
def sequence : List (Row 816) := candidateSeq
theorem sequence_ok : priority (tree.items.map Prod.snd) = sequence := by decide +kernel
end E8So16InstantonComplex.Stream
