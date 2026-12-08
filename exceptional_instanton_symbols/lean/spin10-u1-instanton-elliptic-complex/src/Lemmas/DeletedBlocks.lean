import Lemmas.DeletedTwo
import Lemmas.SplitCompactBlock
namespace Spin10InstantonComplex
noncomputable section
abbrev DelFiber (k : ℕ) (q : Fin 32) := {t : DelRow k // rowXor (delLift t).val = q}
def delBlockZ (n : ℕ) (q : Fin 32) : Matrix (DelFiber (n+3) q) (tailIdx n) ℤ :=
  fun r g => deletedMatrixZ (n+1) r.val (compactColEquiv n q g).val
theorem deletedMatrix_blocks (n : ℕ) : ((deletedMatrixZ (n+1)).map (fun q : ℤ => (q : ℂ))).rank = ∑ q : Fin 32, ((delBlockZ n q).map (fun z : ℤ => (z : ℂ))).rank := by
  let A := (deletedMatrixZ (n+1)).map (fun z : ℤ => (z : ℂ))
  let u := fun t : DelRow (n+3) => rowXor (delLift t).val
  have H (t : DelRow (n+3)) (g : tailIdx (n+1)) (h : A t g ≠ 0) : u t = colXor (n+1) g := by
    apply tailZ_xor_support (n+1) g (delLift t); intro hz; exact h (by change ((tailZ (n+1) g (delLift t) : ℤ) : ℂ) = 0; simp [hz])
  rw [matrix_rank_sum_fibers A u (colXor (n+1)) H]
  apply Finset.sum_congr rfl; intro q _
  exact (Matrix.rank_submatrix _ (Equiv.refl (DelFiber (n+3) q)) (compactColEquiv n q)).symm

theorem deletedHilbert_twoSums
    (h₃ : (∑ q : Fin 32, ((delBlockZ 0 q).map (fun z : ℤ => (z : ℂ))).rank) = 1394)
    (h₄ : (∑ q : Fin 32, ((delBlockZ 1 q).map (fun z : ℤ => (z : ℂ))).rank) = 19409)
    (k : Fin 4) (a : Fin 32) : Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k := by
  apply deletedHilbert_oneMatrix _ k a
  intro i; fin_cases i
  · exact deletedMatrix_two
  · exact (deletedMatrix_blocks 0).trans h₃
  · exact (deletedMatrix_blocks 1).trans h₄
end
end Spin10InstantonComplex
