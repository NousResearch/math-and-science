import Lemmas.QuarticSmallRepsOneRelations
namespace E8So16InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def child (j : Fin 27) : Fin 28 := Fin.ofNat 28 (if j.val<15 then j.val+13 else j.val-14)
private def parent (p : Fin 28) : Fin 28 := if 13 ≤ p.val then 0 else if p=1 ∨ p=7 then 18 else if p=2 ∨ p=8 then 14 else 13
private def three (x y z : Fin 128) : Fin 4 → Fin 128 := ![0,min x (min y z),max (min x y) (min (max x y) z),max x (max y z)]
private def rr (j : Fin 27) : Fin 4 → Fin 128 := let x := srV (child j); let y := srV (parent (child j)); three x y (srLast x y)
private def tup (j : Fin 27) : IncTuple 4 := ⟨rr j,Fin.strictMono_iff_lt_succ.mpr ((by decide +kernel : ∀ j (k : Fin 3), rr j k.castSucc < rr j k.succ) j)⟩
private def row (j : Fin 27) : QuarticRow false srOne := ⟨tup j,(by decide +kernel : ∀ j, quarticKeep false srOne (tup j)) j⟩
private def Z : Matrix (Fin 27) (Fin 27) ℤ := (quarticBlockZ false srOne).submatrix row (srOneCol ∘ child)
private def triB (i j : Fin 27) : Bool := decide (j.val ≤ i.val) || (Z i j == 0)
private theorem tri : ∀ i j, triB i j = true := by decide +kernel
private theorem diagN : ∀ i, Z i i ≠ 0 := by decide +kernel
private noncomputable abbrev A := (quarticBlockZ false srOne).map (Int.cast : ℤ → ℂ)
private theorem lower : 27 ≤ A.rank := by
  let C := A.submatrix row (srOneCol ∘ child)
  have he (i j) : C i j = (Z i j : ℂ) := rfl
  have ht : C.IsLowerTriangular := by
    intro i j h; change i.val < j.val at h
    have hz : Z i j = 0 := by simpa [triB,Nat.not_le_of_lt h] using tri i j
    rw [he,hz,Int.cast_zero]
  have hd : C.det ≠ 0 := by rw [Matrix.det_of_isLowerTriangular C ht]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => by rw [he]; exact_mod_cast diagN i)
  have hr := C.rank_of_isUnit (C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  exact (by simpa using hr.ge : 27 ≤ C.rank).trans (A.rank_submatrix_le _ _)
private theorem upper : A.rank ≤ 27 := by
  classical
  let B := A.submatrix id (fun j : Fin 27 => srOneCol j.succ)
  have rel : ∑ p, A.col (srOneCol p) = 0 := by
    funext r; simp only [Finset.sum_apply]; change ∑ p, (quarticBlockZ false srOne r (srOneCol p) : ℂ) = 0; exact_mod_cast srOneRelation r
  rw [Fin.sum_univ_succ] at rel
  have h0 : A.col (srOneCol 0) = -∑ j, B.col j := eq_neg_of_add_eq_zero_left rel
  have incl : Submodule.span ℂ (Set.range A.col) ≤ Submodule.span ℂ (Set.range B.col) := by
    apply Submodule.span_le.mpr; rintro _ ⟨q,rfl⟩; obtain ⟨p,rfl⟩ := srOneCover q
    refine Fin.cases ?_ (fun j => Submodule.subset_span ⟨j,rfl⟩) p
    rw [h0]; exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun j _ => Submodule.subset_span ⟨j,rfl⟩))
  have hr : A.rank ≤ B.rank := by simpa only [Matrix.rank_eq_finrank_span_cols] using Submodule.finrank_mono incl
  exact hr.trans (B.rank_le_card_width.trans_eq (Fintype.card_fin 27))
theorem quartic_small_kneser (d : Bool) : qRank d (fun _ => 1) = if d then 0 else 27 := by
  cases d with
  | false => exact le_antisymm upper lower
  | true => exact Nat.eq_zero_of_le_zero ((smallRep_rank_le true srOne).trans_eq (by decide +kernel : (smallRepCols true srOne).length = 0))
end E8So16InstantonComplex
