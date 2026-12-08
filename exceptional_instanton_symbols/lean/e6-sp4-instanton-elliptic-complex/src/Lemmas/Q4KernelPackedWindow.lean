import Lemmas.Q4FullWindow192
namespace E6Sp4InstantonComplex.Q4Replay
open Lean Elab Command
set_option Elab.async false
/-- Full 16-bucket sum from 16 independently certified packed ranks. -/
elab "packed_window_cert " nm:ident a:num " = " n:num : command => do
  let mut names := #[]
  let mut nums := #[]
  for i in [0:4] do
    let k := a.getNat+4*i
    let b := Syntax.mkNumLit (toString k)
    let h := mkIdent (nm.getId.appendAfter s!"_q{i}")
    elabCommand (← `(full_quarter_cert $h $b))
    names := names.push h
    nums := nums.push (Syntax.mkNumLit (toString (q4FastFineWindow false k 4)))
  let #[h0,h1,h2,h3] := names | throwError "four quarters required"
  let #[u,v,w,z] := nums | throwError "four values required"
  elabCommand (← `(theorem $nm : Q4Fine.window false $a 16 = $n := window_of_four (a:=$a) (s:=$u) (t:=$v) (u:=$w) (v:=$z) $h0 $h1 $h2 $h3))
end E6Sp4InstantonComplex.Q4Replay
