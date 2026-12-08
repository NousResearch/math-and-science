import Lemmas.Q4KernelFineCommand
namespace E6Sp4InstantonComplex.Q4Replay
open Lean Elab Command
set_option Elab.async false
theorem four_scores (a u v w z : ℕ) (h0 : q4FastFineScore false a = u) (h1 : q4FastFineScore false (a+1) = v) (h2 : q4FastFineScore false (a+2) = w) (h3 : q4FastFineScore false (a+3) = z) : q4FastFineWindow false a 4 = u+(v+(w+z)) := by
  change q4FastFineScore false a + (q4FastFineScore false (a+1) + (q4FastFineScore false (a+2) + (q4FastFineScore false (a+3) + 0))) = _
  rw [h0,h1,h2,h3,Nat.add_zero]
elab "full_quarter_cert " nm:ident a:num : command => do
  let mut names := #[]
  for i in [0:4] do
    let n := Syntax.mkNumLit (toString (a.getNat+i))
    let h := mkIdent (nm.getId.appendAfter s!"_b{i}")
    elabCommand (← `(full_bucket_cert $h $n))
    names := names.push h
  let #[h0,h1,h2,h3] := names | throwError "four scores required"
  let n := Syntax.mkNumLit (toString (q4FastFineWindow false a.getNat 4))
  elabCommand (← `(theorem $nm : q4FastFineWindow false $a 4 = $n := four_scores $a _ _ _ _ $h0 $h1 $h2 $h3))
end E6Sp4InstantonComplex.Q4Replay
