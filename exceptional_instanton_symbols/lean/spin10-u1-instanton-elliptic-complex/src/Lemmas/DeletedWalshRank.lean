import Lemmas.WalshSparseSupport
import Lemmas.DeletedThreeNumeric

namespace Spin10InstantonComplex
open SparseRank

/-- The Walsh matrix with rows containing slot zero removed, but with all columns retained. -/
def deletedWalshZ (n : ℕ) : Matrix (DelRow (n+2)) (tailIdx n) ℤ :=
  fun r g => walshZ n g (delLift r)

theorem delIdeal_finrank_walsh (n : ℕ) : Module.finrank ℂ (delIdeal (n+2)) =
    ((deletedWalshZ n).map (fun z : ℤ => (z : ℂ))).rank := by
  have he : ((deletedWalshZ n).map (fun z : ℤ => (z : ℂ))).col = delProj (n+2) ∘ wTailC n := rfl
  change Module.finrank ℂ ((splitTail n).map (delProj (n+2))) = _
  rw [Matrix.rank_eq_finrank_span_cols,he,Set.range_comp,← Submodule.map_span,← walsh_tail_spans]

theorem deletedMatrix_rank_walsh (n : ℕ) :
    ((deletedMatrixZ n).map (fun z : ℤ => (z : ℂ))).rank =
      ((deletedWalshZ n).map (fun z : ℤ => (z : ℂ))).rank :=
  (delIdeal_finrank_matrix n).symm.trans (delIdeal_finrank_walsh n)

theorem deletedQuot_add_walsh_rank (n : ℕ) (a : Fin 32) :
    Module.finrank ℂ (CF (n+2) ⧸ splitAug (n+1) (axis a)) +
      ((deletedWalshZ n).map (fun z : ℤ => (z : ℂ))).rank = Nat.choose 31 (n+2) := by
  rw [deleted_axis_congr,delQuot_rank,← delIdeal_finrank_walsh,← delRow_finrank]
  exact (delIdeal (n+2)).finrank_quotient_add_finrank

/-- Discharge all deleted Hilbert degrees using only the actual quartic Walsh matrix rank. -/
theorem deletedHilbert_of_walsh_quartic
    (h₄ : ((deletedWalshZ 2).map (fun z : ℤ => (z : ℂ))).rank = 19409)
    (k : Fin 4) (a : Fin 32) :
    Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k := by
  apply deletedHilbert_twoSums deletedThree_numeric _ k a
  exact (deletedMatrix_blocks 1).symm.trans ((deletedMatrix_rank_walsh 2).trans h₄)

/-- Exact rational elimination of the filtered columns computes the rank over any
characteristic-zero field. The column list need only cover the formal indices. -/
theorem deletedWalshSparse_rank (K : Type*) [Field K] [CharZero K]
    (n : ℕ) (js : List (tailIdx n)) (cover : ∀ j, j ∈ js) :
    ((deletedWalshZ n).map (fun z : ℤ => (z : K))).rank = rank (js.map (wSparseDelete 0 n)) :=
  rank_matrix_keys K (deletedWalshZ n) (fun t => wKey (delLift t)) _ js cover
    (wSparseDelete_delLift n) (wSparseDelete_outside n)

/-- Sum independent weight-block ranks; no row enumeration or support tests are required. -/
theorem deletedWalsh_rank_blocks (K : Type*) [Field K] [CharZero K]
    (n : ℕ) (bs : List ℕ) (batch : ℕ → List (tailIdx n)) (hn : bs.Nodup)
    (cover : ∀ j, j ∈ bs.flatMap batch)
    (tags : ∀ b ∈ bs, ∀ j ∈ batch b, weightTail n j = b) :
    ((deletedWalshZ n).map (fun z : ℤ => (z : K))).rank =
      (bs.map (fun b => rank ((batch b).map (wSparseDelete 0 n)))).sum := by
  apply rank_matrix_blocked K (deletedWalshZ n) (fun t => wKey (delLift t)) _
    (fun s => ∑ i ∈ s, weightSlot i) bs batch hn cover (wSparseDelete_delLift n) (wSparseDelete_outside n)
  intro b hb x hx r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact wSparseDelete_supported 0 n j r (fun e => hr (e.trans (tags b hb j hj)))

/-- In particular, a rational matrix rank can be supplied instead of a complex one. -/
theorem deletedWalsh_rank_eq_complex (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((deletedWalshZ n).map (fun z : ℤ => (z : K))).rank =
      ((deletedWalshZ n).map (fun z : ℤ => (z : ℂ))).rank := by
  classical
  let js := (Finset.univ : Finset (tailIdx n)).toList
  have h (j : tailIdx n) : j ∈ js := by simp [js]
  exact (deletedWalshSparse_rank K n js h).trans (deletedWalshSparse_rank ℂ n js h).symm

end Spin10InstantonComplex
