import Lemmas.QuarticFullIndex
import Lemmas.QuarticHalfBlocks
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice Lean Elab Command
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem segment_step (s n a v : ℕ) (h : Fdim s = a) (j : segmentRank (s+1) n = v) : segmentRank s (n+1) = a+v := by simp only [segmentRank,List.range'_succ,List.map_cons,List.sum_cons] at *; rw [h,j]
theorem segment_nil (s : ℕ) : segmentRank s 0 = 0 := by simp [segmentRank]
elab "full_seg " first:num count:num "as " out:ident : command => do
  let beg := first.getNat; let len := count.getNat
  let mut term ← `(segment_nil $(quote (beg+len)))
  let mut subtotal := 0
  for z in [:len] do
    let k := beg+len-1-z
    let b := quote k
    let n := (RankCert.rank? 200 (batch false (inds (Fin.ofNat 1024 k)))).getD 100000
    let nam := mkIdent (Name.mkSimple ("frank_"++toString k))
    elabCommand (← `(theorem $nam : Fdim $b = $(quote n) := by apply inds_rank ($b : Fin 1024); decide +kernel))
    term ← `(segment_step $b $(quote z) $(quote n) $(quote subtotal) $nam $term)
    subtotal := subtotal+n
  elabCommand (← `(theorem $out : segmentRank $first $count = $(quote subtotal) := $term))
full_seg 384 129 as tail384
end E6Su6Sp1InstantonComplex.FullIndex
