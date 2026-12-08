import Lemmas.QuartWeightSourceChecks
namespace E8E7Sp1InstantonComplex.QuartWeights
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
elab "weight_band " off:num " to " stop:num " as " thm:ident : command => do
  let s := off.getNat; let t := stop.getNat
  let init := mkIdent (Name.mkSimple ("inputStart" ++ toString s))
  elabCommand (← `(private lemma $init : inputBand $off 0 = true := rfl))
  let mut prev := init
  for i in [s:t] do
    let n := Syntax.mkNumLit (toString (i-s))
    let next := Syntax.mkNumLit (toString (i+1-s))
    let nm := if i+1 == t then thm else mkIdent (Name.mkSimple ("inputBefore" ++ toString s ++ "_" ++ toString (i+1)))
    elabCommand (← `(lemma $nm : inputBand $off $next = true := band_append $off $n 1 $prev (by decide +kernel)))
    prev := nm
weight_band 16 to 32 as band16
end E8E7Sp1InstantonComplex.QuartWeights
