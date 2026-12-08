import Lemmas.RankQuarticResidueOne
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior RankBridge RankFast
open private group_iff splitCol offEq from Lemmas.RankQuarticBuckets
open private inSlice from Lemmas.RankQuarticBlocks
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def letterW : Array ℤ := eval% Array.ofFn wt
private theorem letterW_ok : ∀ i : U, letterW[i.val]! = wt i := by decide +kernel
def fastW (p : Ix) := letterW[p.1.val]! + off p.2
theorem fastW_ok (p : Ix) : fastW p = colW p := by simp only [fastW,letterW_ok,offEq,splitCol]
def fine (b : ℕ) := (group (Fin.ofNat 64 b)).filter (fun p => decide ((fastW p % 1024).toNat = b))
theorem fine_mem (b : ℕ) (p : Ix) : p ∈ fine b ↔ cg 1024 p = b := by
  simp only [fine,List.mem_filter,decide_eq_true_eq,fastW_ok,group_iff]
  change ((colW p % (64:ℤ)).toNat = b%64 ∧ (colW p % (1024:ℤ)).toNat=b) ↔ (colW p % (1024:ℤ)).toNat=b
  constructor
  · exact And.right
  · intro h; refine ⟨?_,h⟩; omega
theorem fine_piece (d : Bool) (b : ℕ) : piece d (slice 1024 b) = piece d (fine b) := by
  have h : subspace (slice 1024 b) = subspace (fine b) := by
    unfold subspace; congr 2; ext p; simp only [Set.mem_ofPred_eq,inSlice,fine_mem]
  simp [piece,h]
theorem fine_total (d : Bool) : Module.finrank ℂ (target d) = ((List.range 1024).map (fun b => Module.finrank ℂ (piece d (fine b)))).sum := by
  rw [block_finrank d 1024 (by decide)]; apply congrArg List.sum; apply List.map_congr_left; intro b _; rw [fine_piece]
def fineIds (b : ℕ) (ns : Array ℕ) := ns.filter (fun n => decide ((fastW (decCol n) % 1024).toNat=b))
theorem fine_ids (b : ℕ) {ns : Array ℕ} (h : ns.toList.map decCol = group (Fin.ofNat 64 b)) : fine b = (fineIds b ns).toList.map decCol := by simp only [fine,←h,List.filter_map,fineIds,Array.toList_filter]; rfl
private def id193 : Array ℕ := eval% fineIds 193 oneIds
private theorem id193_ok : id193 = fineIds 193 oneIds := by decide +kernel
theorem mixed193 : Module.finrank ℂ (piece false (fine 193)) = 101 ∧ Module.finrank ℂ (piece true (fine 193)) = 95 := by
  rw [fine_ids 193 residue_one_ids,←id193_ok]; constructor <;> apply slice_rank (f:=200) <;> decide +kernel
end E6Su6Sp1InstantonComplex.RankSlice
