import Lemmas.PackedRank
import Lemmas.QCertRoot65
open Lean Elab Command
namespace E7Spin12Sp1InstantonComplex.PackedFour
/-- Emit one kernel-checked block theorem per entry and a membership-indexed rank table. -/
elab "packedDelBTable " tbl:ident cert:ident " := " "[" entries:term,* "]" : command => do
  elabCommand (← `(def $tbl : List (List ℤ × ℕ) := [$entries,*]))
  let mut names : Array (TSyntax `ident) := #[]
  for en in entries.getElems do
    let nm := mkIdent (cert.getId.appendAfter s!"_r{names.size}")
    elabCommand (← `(theorem $nm : qcRepRank true ($en : List ℤ × ℕ).1 = ($en : List ℤ × ℕ).2 := by
      apply block_rank (f:=200); decide +kernel))
    names := names.push nm
  let mut pr ← `(term| List.forall_mem_nil _)
  for nm in names.reverse do
    pr ← `(term| List.forall_mem_cons.mpr ⟨$nm, $pr⟩)
  elabCommand (← `(theorem $cert : ∀ p ∈ $tbl, qcRepRank true p.1 = p.2 := $pr))
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
packedDelBTable delB01 delB01_spec := [([0,0,2,2,2,2,4],0), ([0,2,2,2,2,4,2],0), ([-2,-2,-2,0,0,2,4],1), ([-2,-2,0,0,2,2,4],1), ([-2,-2,0,0,4,4,2],1), ([-2,-2,2,2,4,4,0],1), ([-2,0,0,2,2,2,4],1), ([-2,0,0,2,4,4,2],1), ([-2,-2,0,0,4,4,0],2), ([-2,0,0,2,4,4,0],2), ([-2,0,2,2,2,4,2],3), ([0,0,0,0,2,2,4],3), ([-2,-2,-2,0,2,4,2],4), ([-2,-2,0,0,0,0,4],4), ([-2,-2,0,2,2,4,2],4), ([-2,0,0,0,0,2,4],4), ([0,2,2,2,2,4,0],4), ([-2,0,2,2,2,4,0],8), ([-2,-2,-2,0,2,4,0],9), ([-2,-2,0,2,2,4,0],9), ([0,0,0,2,2,4,2],9), ([-2,2,2,2,2,2,2],10), ([-2,0,0,0,2,4,2],13)]
end E7Spin12Sp1InstantonComplex.PackedFour
