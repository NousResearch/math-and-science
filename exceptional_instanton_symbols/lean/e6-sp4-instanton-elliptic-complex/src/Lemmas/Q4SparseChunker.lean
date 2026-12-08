import Lemmas.Q4SparseCheck
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0
open Lean Elab Command
syntax "checkRowRange " ident " from " term " using " term " size " num " batches " num : command
elab_rules : command
  | `(checkRowRange $n:ident from $xs:term using $pred:term size $sz:num batches $nb:num) => do
    let mut tail := xs
    let mut prfs : Array (TSyntax `term) := #[]
    for i in [:nb.getNat] do
      let rem := mkIdent (n.getId.appendAfter s!"_r{i}")
      let cert := mkIdent (n.getId.appendAfter s!"_p{i}")
      elabCommand (← `(def $rem := $tail))
      elabCommand (← `(theorem $cert : (List.take $sz $rem).all $pred = true := by decide +kernel))
      prfs := prfs.push (← `($cert))
      tail ← `(List.drop $sz $rem)
    let last := mkIdent (n.getId.appendAfter "_last")
    elabCommand (← `(theorem $last : ($tail).all $pred = true := by decide +kernel))
    let mut pf : TSyntax `term ← `($last)
    for p in prfs.reverse do pf ← `(splitAll $sz $p $pf)
    elabCommand (← `(theorem $n : ($xs).all $pred = true := $pf))
checkRowRange testRows from ([1,2,3,4,5,6,7] : List Nat) using (fun k => decide (k<10)) size 2 batches 3
#print axioms testRows
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0
