import Lemmas.QuarticPairTable
import Lemmas.QuarticMergeBenchmark
namespace E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
open RankExterior
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable def dim (k : ℕ) := Module.finrank ℂ (piece true (fine k))
def run (k : ℕ) := RankCert.mergeRank? 200 (batch true (delCols (Fin.ofNat 1024 k)))
private theorem spec (k : ℕ) (hk : k<1024) {n : ℕ} (h : run k = some n) : dim k = n := by
  let b := Fin.ofNat 1024 k
  have hb : b.val=k := Nat.mod_eq_of_lt hk
  change Module.finrank ℂ (piece true (fine k)) = n; rw [←hb,screened_piece true b _ (del_mem b)]; exact merge_slice_rank _ _ h
def check (start : ℕ) (ns : List ℕ) := ns.zipIdx.all (fun p => decide (run (start+p.2) = some p.1))
def claim (s len v : ℕ) := ((List.range' s len).map dim).sum = v
theorem chunk {s len v : ℕ} (ns : List ℕ) (hlen : ns.length=len) (hs : s+len≤1024) (hc : check s ns = true) (hv : ns.sum=v) : claim s len v := by
  subst len; subst v; unfold claim; congr 1; apply List.ext_getElem <;> simp only [List.length_map,List.length_range']
  intro i hi hj; rw [List.getElem_map,List.getElem_range']; simp only [Nat.one_mul]
  apply spec _ (by omega); exact of_decide_eq_true (List.forall_mem_zipIdx'.mp (List.all_eq_true.mp hc) i hi)
theorem join {s k l m n : ℕ} (a : claim s k m) (b : claim (s+k) l n) : claim s (k+l) (m+n) := by
  unfold claim at *; rw [←List.range'_append,List.map_append,List.sum_append,a]; simpa using congrArg (m+·) b
open Lean Elab Command
elab "delchunk " nm:ident s:num len:num : command => do
  let start := s.getNat; let length := len.getNat
  let mut ns := #[]; let mut total := 0
  for k in [start:start+length] do
    let some r := run k | throwError "rank computation exhausted at {k}"
    ns := ns.push (Syntax.mkNumLit (toString r)); total := total+r
  let nsT ← `([$[$ns],*])
  let totalT := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $nm : claim $s $len $totalT := chunk $nsT (by decide) (by decide) (by decide +kernel) (by decide)))
delchunk study 384 16
#check study
end E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
