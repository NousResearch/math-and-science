import Lemmas.QuarticSmallRepsEnum
import Lemmas.QuarticSwapRank
namespace E8So16InstantonComplex
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
def smallDiagWeight : Fin 4 → Weight 4 := ![![2,2,1,1,1,1,0,0],![2,1,1,1,1,1,1,0],![2,2,2,1,1,1,1,0],![3,1,1,1,1,1,1,1]]
private def N (d : Bool) : Fin 4 → ℕ := if d then ![0,0,15,21] else ![1,6,22,28]
private theorem widths : ∀ i d, (smallRepCols d (smallDiagWeight i)).length = N d i := by decide +kernel
private abbrev Exhibit := Fin 128 × Fin 128 × Fin 120 × (Fin 4 → Fin 128)
private def data : Fin 4 → List Exhibit := ![
[(0,1,118,![0,1,2,29])],
[(0,1,58,![0,1,6,56]), (0,2,78,![0,2,5,56]), (0,4,94,![0,3,4,56]), (0,8,106,![0,3,8,52]), (0,16,114,![0,3,16,44]), (0,32,118,![0,3,28,32])],
[(0,3,33,![0,3,13,50]), (1,2,34,![1,2,12,51]), (0,2,57,![0,2,13,51]), (1,3,58,![1,3,12,50]), (0,1,77,![0,1,14,51]), (2,3,78,![2,3,12,49]), (0,7,94,![0,7,8,51]), (1,6,94,![1,6,8,51]), (2,5,94,![2,5,8,51]), (3,4,94,![3,4,9,50]), (0,11,106,![0,4,11,51]), (1,10,106,![1,4,10,51]), (2,9,106,![2,4,9,51]), (3,8,106,![3,5,8,50]), (0,19,114,![0,4,19,43]), (1,18,114,![1,4,18,43]), (2,17,114,![2,4,17,43]), (3,16,114,![3,5,16,42]), (0,35,118,![0,4,27,35]), (1,34,118,![1,4,27,34]), (2,33,118,![2,4,27,33]), (3,32,118,![3,5,26,32])],
[(0,1,9,![0,1,14,79]), (0,2,13,![0,2,13,79]), (0,4,17,![0,4,11,79]), (0,8,21,![0,7,8,79]), (0,16,25,![0,7,16,87]), (0,32,29,![0,7,32,103]), (0,127,33,![0,7,56,127]), (1,2,38,![1,2,12,79]), (1,4,42,![1,4,10,79]), (1,8,46,![1,6,8,79]), (1,16,50,![1,6,16,87]), (1,32,54,![1,6,32,103]), (1,127,58,![1,6,56,127]), (2,4,62,![2,4,9,79]), (2,8,66,![2,5,8,79]), (2,16,70,![2,5,16,87]), (2,32,74,![2,5,32,103]), (2,127,78,![2,5,56,127]), (4,8,82,![3,4,8,79]), (4,16,86,![3,4,16,87]), (4,32,90,![3,4,32,103]), (4,127,94,![3,4,56,127]), (8,16,98,![3,8,16,91]), (8,32,102,![3,8,32,107]), (8,127,106,![3,8,52,127]), (16,32,110,![3,16,32,115]), (16,127,114,![3,16,44,127]), (32,127,118,![3,28,32,127])]]
private def x (i : Fin 4) (d : Bool) (j : Fin (N d i)) := ((data i).filter (fun t => !d || t.1 != 0)).getD j.val default
variable (i : Fin 4) (d : Bool) (j : Fin (N d i))
private def col0 : QuarticColumn := (⟨((x i d j).1,(x i d j).2.1),(by decide +kernel : ∀ i d j, (x i d j).1 < (x i d j).2.1) i d j⟩,(x i d j).2.2.1)
private def col : QuarticFiber (smallDiagWeight i) := ⟨col0 i d j,(by decide +kernel : ∀ i d j, quarticColWeight (col0 i d j) = smallDiagWeight i) i d j⟩
private def tup : IncTuple 4 := ⟨(x i d j).2.2.2,Fin.strictMono_iff_lt_succ.mpr ((by decide +kernel : ∀ i d j, ∀ k : Fin 3, (x i d j).2.2.2 k.castSucc < (x i d j).2.2.2 k.succ) i d j)⟩
private def row : QuarticRow d (smallDiagWeight i) := ⟨tup i d j,(by decide +kernel : ∀ i d j, quarticKeep d (smallDiagWeight i) (tup i d j)) i d j⟩
private theorem minor : ∀ i d (j k : Fin (N d i)), quarticBlockZ d (smallDiagWeight i) (row i d j) (col i d k) ≠ 0 ↔ j=k := by decide +kernel
theorem quartic_small_diagonal_ranks : ∀ i : Fin 4, ∀ d : Bool, qRank d (smallDiagWeight i) = (if d then (![0,0,15,21] : Fin 4 → ℕ) i else (![1,6,22,28] : Fin 4 → ℕ) i) := by
  intro i d
  suffices hh : qRank d (smallDiagWeight i) = N d i by cases d <;> exact hh
  apply le_antisymm ((smallRep_rank_le _ _).trans_eq (widths i d))
  classical
  let A := (quarticBlockZ d (smallDiagWeight i)).map (Int.cast : ℤ → ℂ)
  let C := A.submatrix (row i d) (col i d)
  have nn (j k : Fin (N d i)) : C j k ≠ 0 ↔ j=k := by simpa [C,A,Matrix.submatrix,Matrix.map_apply] using (minor i d j k)
  have he : C = Matrix.diagonal (fun j => C j j) := by ext j k; by_cases h : j=k <;> simp [Matrix.diagonal,h,show j ≠ k → C j k = 0 from fun z => not_not.mp (fun t => z ((nn j k).mp t))]
  have sub := A.rank_submatrix_le (row i d) (col i d); change C.rank ≤ _ at sub
  rw [he,Matrix.rank_diagonal] at sub
  have en : ∀ j, C j j ≠ 0 := fun j => (nn j j).mpr rfl
  simpa [en] using sub
end E8So16InstantonComplex
