import Lemmas.WalshQuarticNumericReps
namespace Spin10InstantonComplex.WQ
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def ordSmall : List Nat := eval% (keys.filter (fun w => (List.range 4).all (fun p => decide (w/8^p%8 ≤ w/8^(p+1)%8)) && decide ((groups w).length ≤ 38)))
def ordSmallValues : List (Nat × Nat) := eval% ordSmall.map rp
open Lean Elab Command
elab "rankTable " nm:ident xs:term "," vals:term "," n:num : command => do
 let mut hs : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[]
 for i in [:n.getNat] do
  let j := Syntax.mkNumLit (toString i)
  let hn := mkIdent (nm.getId.appendAfter s!"_p{i}")
  elabCommand (← `(theorem $hn : rp (eval% (($xs)[$j]!)) = eval% (($vals)[$j]!) := by decide +kernel))
  hs := hs.push (← `(Lean.Parser.Tactic.rwRule| $hn:term))
 elabCommand (← `(theorem $nm : ($xs).map rp = $vals := by change (eval% ($xs : List Nat)).map rp = (eval% ($vals : List (Nat × Nat))); simp only [List.map_cons,List.map_nil]; rw [$[$hs],*]))
rankTable sorted91 ordSmall, ordSmallValues, 91
#check sorted91
end Spin10InstantonComplex.WQ
