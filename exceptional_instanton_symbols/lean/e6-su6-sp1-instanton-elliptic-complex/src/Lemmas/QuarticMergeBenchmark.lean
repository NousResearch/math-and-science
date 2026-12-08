import Lemmas.QuarticMergeRank
import Lemmas.QuarticExactWeight
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior RankBridge RankFast RankDelete
/-- Apply the exact merge checker to either actual quartic slice. -/
theorem merge_slice_rank (d : Bool) (l : List Ix) {f n : ℕ} (h : RankCert.mergeRank? f (batch d l) = some n) : Module.finrank ℂ (piece d l) = n := by
  let J := {p // p ∈ l}; let js : List J := l.attach
  have hcov (j : J) : j ∈ js := List.mem_attach _ _
  have he : subspace l = Submodule.span ℂ (Set.range (fun j : J => column j.1)) := by
    unfold subspace; congr 1; ext v; constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩
    · rintro ⟨⟨p,hp⟩,rfl⟩; exact ⟨p,hp,rfl⟩
  cases d
  · change Module.finrank ℂ (subspace l) = _; rw [he,compressed (fun j : J => row4 j.1) js hcov]; apply RankCert.merge_rank (f:=f)
    have e : js.map (fun j : J => encode (row4 j.1)) = batch false l := by simp only [js,batch,Bool.false_eq_true,ite_false,fast4_eq]; exact List.attach_map_val (f:=fun p => encode (row4 p))
    rw [e]; exact h
  · change Module.finrank ℂ ((subspace l).map (erase 0)) = _; rw [he,Submodule.map_span,←Set.range_comp]
    have he' : (erase 0) ∘ (fun j : J => column j.1) = fun j t => (val (clipped (row4 j.1)) t : ℂ) := funext (fun j => erase_row (k:=3) _)
    rw [he',compressed (fun j : J => clipped (row4 j.1)) js hcov]; apply RankCert.merge_rank (f:=f)
    have e : js.map (fun j : J => encode (clipped (row4 j.1))) = batch true l := by simp only [js,batch,ite_true,fast4_eq,clip_encode]; exact List.attach_map_val (f:=fun p => encode (clipped (row4 p)))
    rw [e]; exact h
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def ids : Array ℕ := eval% ((fine 192).map colCode).toArray
private theorem idsOK : ids.toList = (fine 192).map colCode := by decide +kernel
private theorem colsOK : ids.toList.map decCol = fine 192 := by rw [idsOK,List.map_map]; simp only [Function.comp_def,decCol_ok]; exact List.map_id _
/-- Non-extreme 230-column residue, with and without deletion. -/
theorem merge_mixed192 : Module.finrank ℂ (piece false (fine 192)) = 105 ∧ Module.finrank ℂ (piece true (fine 192)) = 99 := by
  rw [←colsOK]; constructor <;> apply merge_slice_rank (f:=200) <;> decide +kernel
end E6Su6Sp1InstantonComplex.RankSlice
