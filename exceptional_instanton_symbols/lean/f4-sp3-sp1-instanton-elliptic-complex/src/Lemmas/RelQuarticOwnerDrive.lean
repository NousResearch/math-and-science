import Lemmas.RelQuarticOwners
namespace F4Sp3Sp1InstantonComplex.RelQ
open Lean Elab Command in
elab "ownerBlocks " id:ident a:num b:num : command => do
  let lo := a.getNat; let toN := b.getNat
  let num := fun (i : Nat) => Syntax.mkNumLit (toString i)
  let mut prev : Ident := id
  for ix in [:((toN-lo+63)/64)] do
    let beginI := lo + ix*64; let endI := min (beginI+64) toN
    let nm := mkIdent (id.getId.appendAfter ("_"++toString beginI)); let k := num beginI; let z := num endI
    elabCommand (← `(theorem $nm : OwnerSpan $k $z := blockOwner _ _ (by decide +kernel)))
    if ix == 0 then prev := nm else
      let joined := mkIdent (id.getId.appendAfter ("_through"++toString endI))
      elabCommand (← `(theorem $joined : OwnerSpan $a $z := mergeOwner $prev $nm)); prev := joined
  elabCommand (← `(theorem $id : OwnerSpan $a $b := $prev))
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
ownerBlocks ownersA 64 1024
end F4Sp3Sp1InstantonComplex.RelQ
