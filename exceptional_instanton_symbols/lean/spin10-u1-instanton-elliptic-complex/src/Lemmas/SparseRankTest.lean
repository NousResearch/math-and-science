import Lemmas.SparseRankCheck
import Lemmas.SplitRankMatrix
namespace Spin10InstantonComplex.SparseRank

def ofRows {I : Type*} (is : List I) (f : I → ℤ) : Col I :=
  is.filterMap fun i => if f i = 0 then none else some (i,(f i : ℚ))

theorem coord_ofRows {I : Type*} [DecidableEq I] (is : List I) (hs : is.Nodup) (f : I → ℤ) (i : I) :
  coord i (ofRows is f) = if i ∈ is then (f i : ℚ) else 0 := by
  induction is with
  | nil => simp [ofRows,coord]
  | cons j js ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hs
    have ih' := ih ht
    unfold ofRows at ih'
    by_cases he : i = j
    · subst j
      by_cases hz : f i = 0 <;> simp [ofRows,hz,coord,ih',hj]
    · by_cases hz : f j = 0 <;> simp [ofRows,he,hz,coord,ih']

/-- Diagonal rows in the mixed two-form coordinates. -/
def diagRow (a : Fin 16) : IncTuple 2 := ⟨![⟨a.val,by omega⟩,⟨a.val+16,by omega⟩],by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
/-- The identity and the five adjacent gamma pairs. -/
def diagGen (a : Fin 6) : SG := if h : a.val = 0 then none else
  some ⟨(⟨2*(a.val-1),by omega⟩, ⟨2*(a.val-1)+1,by omega⟩),show 2*(a.val-1) < 2*(a.val-1)+1 by omega⟩

def diagMatrix : Matrix (Fin 16) (Fin 6) ℤ := (tailMatrixZ 0).submatrix diagRow diagGen

def diagCols (g : Fin 6) := ofRows (List.finRange 16) (fun i => diagMatrix i g)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem diagonalBlock_rank : (diagMatrix.map (fun z : ℤ => (z : ℂ))).rank = 6 := by
  rw [rank_matrix ℂ diagMatrix diagCols (List.finRange 6) List.mem_finRange (by
    intro j i; simp [diagCols,coord_ofRows _ (List.nodup_finRange _)])]
  decide +kernel

/-- Signed triangle-to-edge boundary matrix, in increasing orientations. -/
def triangles (n : Nat) : List (Col (Fin n × Fin n)) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).filterMap fun k => if i < j ∧ j < k then
      some [((j,k),1),((i,k),-1),((i,j),1)] else none
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
example : rank (triangles 6) = 10 := by decide +kernel

example : rank ([[(0,2),(1,3)],[(0,1),(1,1)],[(1,1)],[(0,3),(0,-3)]] : List (Col (Fin 2))) = 2 := by decide +kernel
end Spin10InstantonComplex.SparseRank
