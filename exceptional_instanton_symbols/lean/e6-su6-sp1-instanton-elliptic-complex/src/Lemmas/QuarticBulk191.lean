import Lemmas.QuarticBulkTail
import Lemmas.QuarticMergeBenchmark
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice RankExterior
open private inds_mem from Lemmas.QuarticFullIndex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem use_ids {b : Fin 1024} {x : Array ℕ} (h : x.toList=(inds b).map colCode) : inds b = x.toList.map decCol := by rw [h,List.map_map]; simp only [Function.comp_def,decCol_ok]; exact (List.map_id _).symm
theorem ranked_ids {b : Fin 1024} {x : Array ℕ} (h : x.toList=(inds b).map colCode) {n : ℕ} (hc : RankCert.mergeRank? 200 (batch false (x.toList.map decCol)) = some n) : Fdim b.val = n := by
  change Module.finrank ℂ (piece false (fine b.val)) = n
  rw [screened_piece false b _ (inds_mem b),use_ids h]; exact merge_slice_rank _ _ hc
private def ds := eval% ((inds 191).map colCode).toArray
private theorem hd : ds.toList = (inds 191).map colCode := by decide +kernel
theorem middle191 : Fdim 191 = 157 := ranked_ids hd (by decide +kernel)
end E6Su6Sp1InstantonComplex.FullIndex
