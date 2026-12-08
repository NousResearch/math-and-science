import Lemmas.Q4KernelFineBucket
namespace E6Sp4InstantonComplex.Q4Replay
open Lean Elab Command
open Lane.Fast ThreeEC
set_option Elab.async false
/-- The compiler proposes both finite lists and their rank. All three are independently checked in the kernel. -/
elab "full_bucket_cert " nm:ident a:num : command => do
  let k := a.getNat
  let nm' s := mkIdent (nm.getId.appendAfter s)
  let xs := nm' "_xs"; let rs := nm' "_rs"; let hx := nm' "_hx"; let hr := nm' "_hr"; let hn := nm' "_hn"
  let n := Syntax.mkNumLit (toString (q4FastFineScore false k))
  elabCommand (← `(private def $xs : List Q4Raw := eval% cachedInputs $a))
  elabCommand (← `(private def $rs : List Row := eval% List.map (q4FastPackedRow false) $xs))
  elabCommand (← `(private theorem $hx : cachedInputs $a = $xs := by decide +kernel))
  elabCommand (← `(private theorem $hr : List.map (q4FastPackedRow false) $xs = $rs := by decide +kernel))
  elabCommand (← `(private theorem $hn : rankFast 1024 $rs = some $n := by decide +kernel))
  elabCommand (← `(theorem $nm : q4FastFineScore false $a = $n := kernel_bucket $a $n $xs $rs $hx $hr $hn))
end E6Sp4InstantonComplex.Q4Replay
