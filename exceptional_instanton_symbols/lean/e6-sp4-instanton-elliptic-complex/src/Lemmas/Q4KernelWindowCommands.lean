import Lemmas.Q4FastFullChunks
namespace E6Sp4InstantonComplex.Q4Replay
open Lean Elab Command
set_option Elab.async false
attribute [local irreducible] q4FastFineWindow Q4Fine.window
/-- Four independent closed computations imply the requested window. -/
theorem window_of_four {a s t u v : ℕ} (h0 : q4FastFineWindow false a 4 = s) (h1 : q4FastFineWindow false (a+4) 4 = t) (h2 : q4FastFineWindow false (a+8) 4 = u) (h3 : q4FastFineWindow false (a+12) 4 = v) : Q4Fine.window false a 16 = s + (t + (u+v)) := by
  rw [Q4Fine.window_add false a 4 12, Q4Fine.window_add false (a+4) 4 8, Q4Fine.window_add false (a+8) 4 4, ←q4Fast_fine_window_eq, h0,h1,h2,h3]
/-- Use compiled code only to propose the four numbers. Each proposal is replayed with the ordinary Lean kernel. -/
elab "full_window_cert " nm:ident a:num " = " n:num : command => do
  let k := a.getNat
  let mut names := #[]
  for i in [0:4] do
    let b := k + 4*i
    let bv := Syntax.mkNumLit (toString b)
    let v := Syntax.mkNumLit (toString (q4FastFineWindow false b 4))
    let hn := mkIdent (nm.getId.appendAfter s!"_p{i}")
    elabCommand (← `(private theorem $hn : q4FastFineWindow false $bv 4 = $v := by decide +kernel))
    names := names.push hn
  let #[h0,h1,h2,h3] := names | throwError "four chunks expected"
  elabCommand (← `(theorem $nm : Q4Fine.window false $a 16 = $n := window_of_four (a := $a) $h0 $h1 $h2 $h3))
end E6Sp4InstantonComplex.Q4Replay
