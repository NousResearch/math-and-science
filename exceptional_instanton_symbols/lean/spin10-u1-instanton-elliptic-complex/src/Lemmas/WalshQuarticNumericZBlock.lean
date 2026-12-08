import Lemmas.WalshQuarticNumericReplay
namespace Spin10InstantonComplex.WQ
open SparseRank
open Lean Elab Command
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
elab "zBlock " nm:ident w:num d:term "," n:num k:num : command => do
 let start := mkIdent (nm.getId.appendAfter "_start")
 elabCommand (← `(def $start : List ZCol := eval% ((((groups $w).map (col $d)).map sortC).map fun c => c.map fun (p,z) => (p,z.num))))
 let hstart := mkIdent (nm.getId.appendAfter "_start_eq")
 elabCommand (← `(theorem $hstart : rank ((groups $w).map (col $d)) = zrank $start := by rw [← rank_sort, zrank]; exact congrArg rank (by decide +kernel)))
 let ops := mkIdent (nm.getId.appendAfter "_ops")
 elabCommand (← `(def $ops : List OpCode := eval% guess $start))
 let mut st : TSyntax `term := ← `($start)
 let mut links : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[(← `(Lean.Parser.Tactic.rwRule| $hstart:term))]
 for i in [:n.getNat] do
  let j := Syntax.mkNumLit (toString (i*k.getNat))
  let op := mkIdent (nm.getId.appendAfter s!"_op{i}")
  elabCommand (← `(def $op : List OpCode := eval% ((($ops).drop $j).take $k)))
  let next := mkIdent (nm.getId.appendAfter s!"_s{i}")
  elabCommand (← `(def $next : Nat × List ZCol := eval% (replay $op $st)))
  let hn := mkIdent (nm.getId.appendAfter s!"_e{i}")
  elabCommand (← `(theorem $hn : replay $op $st = $next := by decide +kernel))
  let hl := mkIdent (nm.getId.appendAfter s!"_link{i}")
  elabCommand (← `(theorem $hl : zrank $st = ($next).1 + zrank ($next).2 := Eq.trans (replay_ok $op $st) (congrArg (fun (t : Nat × List ZCol) => t.1 + zrank t.2) $hn)))
  links := links.push (← `(Lean.Parser.Tactic.rwRule| $hl:term)); st ← `(($next).2)
 elabCommand (← `(theorem $nm : rank ((groups $w).map (col $d)) = eval% (rank ((groups $w).map (col $d))) := by rw [$[$links],*] <;> decide +kernel))
zBlock center_deleted 74898 true, 12 16
end Spin10InstantonComplex.WQ
