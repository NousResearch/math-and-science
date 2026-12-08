import Lemmas.QuarticBulk191
namespace E6Su6Sp1InstantonComplex.FullCore
open FullIndex RankSlice Lean Elab Command
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
elab "core_seg " first:num count:num "as " out:ident : command => do
  let beg := first.getNat; let len := count.getNat
  let mut term ← `(segment_nil $(quote (beg+len)))
  let mut subtotal := 0
  for z in [:len] do
    let k := beg+len-1-z; let b := quote k
    let some n := RankCert.mergeRank? 200 (batch false (inds (Fin.ofNat 1024 k))) | throwError "fuel exhausted: {k}"
    let nam := mkIdent (Name.mkSimple ("frank_"++toString k)); let ds := mkIdent (Name.mkSimple ("ids_"++toString k)); let eq := mkIdent (Name.mkSimple ("idsEq_"++toString k))
    elabCommand (← `(def $ds : Array ℕ := eval% ((inds ($b : Fin 1024)).map colCode).toArray))
    elabCommand (← `(theorem $eq : ($ds).toList = (inds ($b : Fin 1024)).map colCode := by decide +kernel))
    elabCommand (← `(theorem $nam : Fdim $b = $(quote n) := ranked_ids $eq (by decide +kernel)))
    term ← `(segment_step $b $(quote z) $(quote n) $(quote subtotal) $nam $term)
    subtotal := subtotal+n
  elabCommand (← `(theorem $out : segmentRank $first $count = $(quote subtotal) := $term))
core_seg 28 4 as core28
#check core28
end E6Su6Sp1InstantonComplex.FullCore
