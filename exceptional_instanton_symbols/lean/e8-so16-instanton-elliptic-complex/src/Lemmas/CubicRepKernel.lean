import Lemmas.CubicRepBridge
namespace E8So16InstantonComplex.CRep
abbrev Entry := Key × ℤ
def insertE (p : Entry) : List Entry → List Entry
 | [] => [p]
 | x::xs => if p.1 ≤ x.1 then p::x::xs else x::insertE p xs
def sortE : List Entry → List Entry
 | [] => []
 | x::xs => insertE x (sortE xs)
lemma iperm (p : Entry) (l : List Entry) : (insertE p l).Perm (p::l) := by
 induction l with
 | nil => exact List.Perm.refl _
 | cons x l ih => simp only [insertE]; split
                  · exact List.Perm.refl _
                  · exact (ih.cons x).trans (List.Perm.swap _ _ _)
lemma sperm (l : List Entry) : (sortE l).Perm l := by induction l with | nil => rfl | cons p l ih => exact (iperm _ _).trans (ih.cons _)
def genK (d : Bool) (p : Col 1) := sortE ((List.ofFn (piece 0 d p) ++ List.ofFn (piece 1 d p) ++ List.ofFn (piece 2 d p)).filterMap id)
def rowsK (d : Bool) (w : Weight 3) := (cols w).map (genK d)
lemma kperm (d : Bool) (p : Col 1) : (genK d p).Perm (gen d p) := (sperm _).trans (List.mergeSort_perm _ _).symm
lemma kmat (d : Bool) (w : Weight 3) : (Sparse.mat (rows d w)).rank = (Sparse.mat (rowsK d w)).rank := by
 let e : Fin (rowsK d w).length ≃ Fin (rows d w).length := finCongr (by simp [rows,rowsK])
 have he : (Sparse.mat (rows d w)).submatrix e id = Sparse.mat (rowsK d w) := by
   ext a u
   change (Sparse.val (((cols w).map (gen d))[(e a).val]) u : ℂ) = (Sparse.val (((cols w).map (genK d))[a.val]) u : ℂ)
   rw [List.getElem_map,List.getElem_map]; exact congrArg Int.cast (val_perm _ _ (kperm _ _).symm _)
 rw [← he]; exact (Matrix.rank_submatrix _ e (Equiv.refl _)).symm
end E8So16InstantonComplex.CRep
namespace E8So16InstantonComplex
theorem cubic_rep_kernel (d : Bool) (w : Weight 3) (s : List CRep.Key) (r : ℕ) (h : Sparse.replay s (CRep.rowsK d w) = some r) : (blockMatrix 1 d w).rank = r := (CRep.block_rank d w).trans ((CRep.kmat d w).trans (Sparse.matrix_rank_of_replay _ s r h))
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
example : (blockMatrix 1 false (![1,1,1,1,1,1,0,0] : Weight 3)).rank = 1 := by
 apply cubic_rep_kernel _ _ [158]; decide +kernel
example : (blockMatrix 1 true (![2,1,1,1,1,1,1,0] : Weight 3)).rank = 6 := by
 apply cubic_rep_kernel _ _ [17208,16700,16954,17462,18478,20256]; decide +kernel
end E8So16InstantonComplex
