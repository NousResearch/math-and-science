import Lemmas.SplitRankMatrix
import Lemmas.TupleDimensions
namespace Spin10InstantonComplex
noncomputable section
open Matrix
theorem cform_finrank (k : ℕ) : Module.finrank ℂ (CF k) = Nat.choose 32 k := by
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_congr ((tupleOrderEquiv k).trans Set.powersetCard.ofFinEmbEquiv), Set.powersetCard.card, Nat.card_fin]
def augMatrixZ (n : ℕ) (a : Fin 32) : Matrix (IncTuple (n+2)) (tailIdx n ⊕ IncTuple (n+1)) ℤ := fun t => Sum.elim (fun g => tailZ n g t) (fun u => wedgeZ (n+1) a (Pi.single u 1) t)
theorem splitAug_finrank_matrix (n : ℕ) (a : Fin 32) : Module.finrank ℂ (splitAug (n+1) (axis a)) = ((augMatrixZ n a).map (fun q : ℤ => (q : ℂ))).rank := by
  let B := Pi.basisFun ℂ (IncTuple (n+1))
  let W := cwedge (n+1) (axis a)
  have hc : ((augMatrixZ n a).map (fun q : ℤ => (q : ℂ))).col = Sum.elim (tailColumn n) (W ∘ B) := by
    funext g t
    rcases g with g|u
    · exact tailZ_cast n g t
    · change (wedgeZ (n+1) a (Pi.single u 1) t : ℂ) = W (B u) t
      have he : (fun s : IncTuple (n+1) => (((Pi.single u 1 : IncTuple (n+1) → ℤ) s : ℤ) : ℂ)) = B u := by funext s; simp [B,Pi.single_apply]
      rw [wedgeZ_cast,he]
  rw [Matrix.rank_eq_finrank_span_cols,hc,Set.Sum.elim_range,Submodule.span_union,← splitTail_span_columns,Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]; rfl

theorem splitHilbert_numeric (h : ∀ i : Fin 3, ((tailMatrixZ i.val).map (fun q : ℤ => (q : ℂ))).rank = ![46,1440,20803] i) (k : Fin 4) : Module.finrank ℂ (CF (k.val+1) ⧸ splitIdeal (k.val+1)) = quotientTarget k := by
  have d := (splitIdeal (k.val+1)).finrank_quotient_add_finrank
  rw [cform_finrank] at d
  have r (i : Fin 3) := (splitTail_finrank_matrix i.val).trans (h i)
  fin_cases k
  · change Module.finrank ℂ (CF 1 ⧸ (⊥ : Submodule ℂ (CF 1))) = 32
    change Module.finrank ℂ (CF 1 ⧸ (⊥ : Submodule ℂ (CF 1))) + Module.finrank ℂ (⊥ : Submodule ℂ (CF 1)) = 32 at d
    simpa using d
  all_goals first | (change Module.finrank ℂ _ + Module.finrank ℂ (splitTail 0) = 496 at d; have e : Module.finrank ℂ (splitTail 0) = 46 := r 0; change _ = 450; omega) | (change Module.finrank ℂ _ + Module.finrank ℂ (splitTail 1) = 4960 at d; have e : Module.finrank ℂ (splitTail 1) = 1440 := r 1; change _ = 3520; omega) | (change Module.finrank ℂ _ + Module.finrank ℂ (splitTail 2) = 35960 at d; have e : Module.finrank ℂ (splitTail 2) = 20803 := r 2; change _ = 15157; omega)

theorem deletedHilbert_numeric (h : ∀ (i : Fin 3) (a : Fin 32), ((augMatrixZ i.val a).map (fun q : ℤ => (q : ℂ))).rank = ![77,1859,23904] i) (k : Fin 4) (a : Fin 32) : Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k := by
  have d := (splitAug k.val (axis a)).finrank_quotient_add_finrank
  rw [cform_finrank] at d
  have r (i : Fin 3) := (splitAug_finrank_matrix i.val a).trans (h i a)
  fin_cases k
  · let e : IncTuple 1 := ⟨fun _ => a, fun i j h => by omega⟩
    have he (f : CF 0) : cwedge 0 (axis a) f e = f ⟨e.val ∘ (0 : Fin 1).succAbove, e.property.comp (Fin.strictMono_succAbove _)⟩ := by simp [cwedge,axis,e]
    have hi : Function.Injective (cwedge 0 (axis a)) := by
      intro f g h; funext t
      have h' := congrFun h e; rw [he,he] at h'
      convert h' using 1 <;> congr 1 <;> apply Subtype.ext <;> funext i <;> exact Fin.elim0 i
    have hb : Module.finrank ℂ (splitAug 0 (axis a)) = 1 := by
      change Module.finrank ℂ ↥((⊥ : Submodule ℂ (CF 1)) ⊔ (cwedge 0 (axis a)).range) = 1
      rw [bot_sup_eq, ← (LinearEquiv.ofInjective _ hi).finrank_eq, cform_finrank]; rfl
    change Module.finrank ℂ _ + Module.finrank ℂ (splitAug 0 (axis a)) = 32 at d
    change _ = 31; omega
  all_goals first | (change Module.finrank ℂ _ + Module.finrank ℂ (splitAug 1 (axis a)) = 496 at d; have e : Module.finrank ℂ (splitAug 1 (axis a)) = 77 := r 0; change _ = 419; omega) | (change Module.finrank ℂ _ + Module.finrank ℂ (splitAug 2 (axis a)) = 4960 at d; have e : Module.finrank ℂ (splitAug 2 (axis a)) = 1859 := r 1; change _ = 3101; omega) | (change Module.finrank ℂ _ + Module.finrank ℂ (splitAug 3 (axis a)) = 35960 at d; have e : Module.finrank ℂ (splitAug 3 (axis a)) = 23904 := r 2; change _ = 12056; omega)
end
end Spin10InstantonComplex
