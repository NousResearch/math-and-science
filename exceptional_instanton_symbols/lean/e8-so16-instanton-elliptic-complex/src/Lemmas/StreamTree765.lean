import Lemmas.StreamCheckedTranspose
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Stream
open Sparse QuarticSparse
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
partial def quoteTree {α} [Inhabited α] [ToExpr α] (l : List (ℕ × α)) : MetaM Expr := do
  if l.isEmpty then return ← mkAppOptM ``Trie.tip #[some (toTypeExpr α)]
  let n := l.length/2; let (k,v) := l[n]!
  let a ← quoteTree (l.take n); let b ← quoteTree (l.drop (n+1))
  let e ← mkAppM ``Trie.node #[a,toExpr k,toExpr v,b]
  if n ≥ 30 && n < 65 then mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `dataBlock) e else return e
elab "candidateTree765" : term => quoteTree (tab original816).toList
elab "candidateAccess765" : term => quoteTree (original.zipIdx.map fun (v,k) => (k,v))
def tree : Trie (Row 816) := candidateTree765
def source : Trie (Row Size) := candidateAccess765
def access (i : Fin 816) := (source.find i.val).getD []
theorem access_ok : ∀ i : Fin 816, access i = original816 i := by decide +kernel
end E8So16InstantonComplex.Stream
