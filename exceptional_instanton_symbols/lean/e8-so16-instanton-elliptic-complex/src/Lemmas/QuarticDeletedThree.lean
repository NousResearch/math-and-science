import Lemmas.QuarticFourRep
namespace E8So16InstantonComplex
open private col cover W from Lemmas.QuarticFourRep
open private colsDrop from Lemmas.QuarticBlocks
noncomputable section
private def ds : Fin 3 → Fin 4 → Fin 128 := ![![1,3,6,28],![2,3,5,28],![2,3,4,29]]
private def dt (j : Fin 3) : IncTuple 4 := ⟨ds j,Fin.strictMono_iff_lt_succ.mpr ((by decide +kernel : ∀ (k : Fin 3) (i : Fin 3), ds k i.castSucc < ds k i.succ) j)⟩
private def drow (j : Fin 3) : QuarticRow true W := ⟨dt j,(by decide +kernel : ∀ k, quarticKeep true W (dt k)) j⟩
private theorem dminor : ∀ i j, quarticBlockZ true W (drow i) (col j.succ) = if i=j then 1 else 0 := by decide +kernel
private lemma zeroCol (r : QuarticRow true W) : quarticBlockZ true W r (col 0) = 0 := by
  have hn : ∀ j, r.val.val j ≠ 0 := r.2.1.resolve_left (by decide)
  change quarticEntryZ r.val 0 7 118 = 0; simp [quarticEntryZ,pairAltZ,axisDeltaZ,hn]
lemma quartic_deleted_three_rep : ((quarticBlockZ true (![2,2,2,2,1,1,0,0] : Weight 4)).map (Int.cast : ℤ → ℂ)).rank = 3 := by
  let A := (quarticBlockZ true W).map (Int.cast : ℤ → ℂ); let cols := fun j : Fin 3 => col j.succ
  change A.rank = 3
  have edge : A.submatrix drow cols = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by ext i j; change (quarticBlockZ true W _ _ : ℂ) = _; rw [dminor,Matrix.one_apply]; split <;> simp_all
  have hl := A.rank_submatrix_le drow cols; rw [edge,Matrix.rank_one,Fintype.card_fin] at hl
  refine le_antisymm ?_ hl
  have eqr : A.rank = (A.submatrix id cols).rank := by
    apply colsDrop
    intro j; obtain ⟨b,rfl⟩ := cover j
    refine Fin.cases ?_ (fun u => Or.inr ⟨u,Or.inl rfl⟩) b
    left; funext r; change (quarticBlockZ true W r (col 0) : ℂ) = 0; exact_mod_cast zeroCol r
  rw [eqr]; exact (A.submatrix id cols).rank_le_card_width.trans_eq (Fintype.card_fin 3)
end
end E8So16InstantonComplex
