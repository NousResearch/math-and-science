import Lemmas.DeletedRows
import Lemmas.DeletedAxisCongr
namespace Spin10InstantonComplex
noncomputable section

def deletedMatrixZ (n : ℕ) : Matrix (DelRow (n+2)) (tailIdx n) ℤ := fun t g => tailZ n g (delLift t)
theorem delIdeal_finrank_matrix (n : ℕ) : Module.finrank ℂ (delIdeal (n+2)) = ((deletedMatrixZ n).map (fun q : ℤ => (q : ℂ))).rank := by
  have he : ((deletedMatrixZ n).map (fun q : ℤ => (q : ℂ))).col = delProj (n+2) ∘ tailColumn n := by funext g t; exact tailZ_cast n g (delLift t)
  change Module.finrank ℂ ((splitTail n).map (delProj (n+2))) = _
  rw [Matrix.rank_eq_finrank_span_cols,he,Set.range_comp,← Submodule.map_span,← splitTail_span_columns]
theorem delRow_finrank (k : ℕ) : Module.finrank ℂ (DelRow k → ℂ) = Nat.choose 31 k := by
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_congr Set.powersetCard.ofFinEmbEquiv,Set.powersetCard.card,Nat.card_fin]
theorem deletedHilbert_oneMatrix (h : ∀ i : Fin 3, ((deletedMatrixZ i.val).map (fun q : ℤ => (q : ℂ))).rank = ![46,1394,19409] i) (k : Fin 4) (a : Fin 32) : Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k := by
  rw [deleted_axis_congr,delQuot_rank]
  have d := (delIdeal (k.val+1)).finrank_quotient_add_finrank
  rw [delRow_finrank] at d
  have r (i : Fin 3) := (delIdeal_finrank_matrix i.val).trans (h i)
  fin_cases k
  · have hb : delIdeal 1 = ⊥ := Submodule.map_bot _
    change Module.finrank ℂ _ + Module.finrank ℂ (delIdeal 1) = 31 at d
    rw [hb,finrank_bot,Nat.add_zero] at d
    change Module.finrank ℂ ((DelRow 1 → ℂ) ⧸ delIdeal 1) = 31; rw [hb]; exact d
  all_goals first | (change Module.finrank ℂ _ + Module.finrank ℂ (delIdeal 2) = 465 at d; have e : Module.finrank ℂ (delIdeal 2) = 46 := r 0; change _ = 419; omega) | (change Module.finrank ℂ _ + Module.finrank ℂ (delIdeal 3) = 4495 at d; have e : Module.finrank ℂ (delIdeal 3) = 1394 := r 1; change _ = 3101; omega) | (change Module.finrank ℂ _ + Module.finrank ℂ (delIdeal 4) = 31465 at d; have e : Module.finrank ℂ (delIdeal 4) = 19409 := r 2; change _ = 12056; omega)
end
end Spin10InstantonComplex
