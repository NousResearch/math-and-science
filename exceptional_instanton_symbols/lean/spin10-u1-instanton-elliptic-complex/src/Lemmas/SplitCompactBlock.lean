import Lemmas.SplitXorRank
namespace Spin10InstantonComplex
private theorem xcancel (a b : Fin 32) : (a ^^^ b) ^^^ b = a := by rw [Fin.xor_assoc (n:=5) rfl,Fin.xor_self,Fin.xor_zero]
private theorem xsolve (a b q : Fin 32) (h : a ^^^ b = q) : q ^^^ b = a := by rw [← h,xcancel]
/-- Delete the first coordinate in each XOR fiber; recover it from the tail. -/
abbrev CompactRow (k : ℕ) (q : Fin 32) := {u : IncTuple k // ∀ j, q ^^^ rowXor u.val < u.val j}
def compactRowEquiv (k : ℕ) (q : Fin 32) : CompactRow k q ≃ {t : IncTuple (k+1) // rowXor t.val = q} where
  toFun u := ⟨⟨Fin.cons (q ^^^ rowXor u.val.val) u.val.val, Fin.strictMono_cons.mpr ⟨u.2,u.val.2⟩⟩, by exact xcancel q (rowXor u.val.val)⟩
  invFun t := ⟨⟨Fin.tail t.val.val,t.val.2.comp Fin.strictMono_succ⟩, by
    have h : t.val.val 0 ^^^ rowXor (Fin.tail t.val.val) = q := t.2
    intro j; change q ^^^ rowXor (Fin.tail t.val.val) < t.val.val j.succ
    rw [xsolve _ _ _ h]; exact t.val.2 (show (0 : Fin (k+1)) < j.succ by change 0 < j.val+1; omega)⟩
  left_inv u := by apply Subtype.ext; apply Subtype.ext; funext j; rfl
  right_inv t := by
    apply Subtype.ext; apply Subtype.ext
    have h : t.val.val 0 ^^^ rowXor (Fin.tail t.val.val) = q := t.2
    change Fin.cons (q ^^^ rowXor (Fin.tail t.val.val)) (Fin.tail t.val.val) = t.val.val
    rw [xsolve _ _ _ h,Fin.cons_self_tail]
/-- Recover the first wedge slot from its XOR fiber and remaining column. -/
def compactColEquiv (n : ℕ) (q : Fin 32) : tailIdx n ≃ {j : tailIdx (n+1) // colXor (n+1) j = q} where
  toFun g := ⟨(q ^^^ colXor n g,g),xcancel _ _⟩
  invFun j := j.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨a,g⟩,h⟩; apply Subtype.ext; change (q ^^^ colXor n g,g) = (a,g); change a ^^^ colXor n g = q at h; rw [← h,xcancel]

def compactBlockZ (n : ℕ) (q : Fin 32) : Matrix (CompactRow (n+2) q) (tailIdx n) ℤ :=
  fun r g => tailZ (n+1) ((compactColEquiv n q g).val) ((compactRowEquiv (n+2) q r).val)
theorem tailMatrix_rank_compact (n : ℕ) : ((tailMatrixZ (n+1)).map (fun q : ℤ => (q : ℂ))).rank = ∑ q : Fin 32, ((compactBlockZ n q).map (fun z : ℤ => (z : ℂ))).rank := by
  rw [tailMatrix_rank_sum_xor]
  apply Finset.sum_congr rfl; intro q _
  exact (Matrix.rank_submatrix ((xorBlockZ (n+1) q).map (fun z : ℤ => (z : ℂ))) (compactRowEquiv (n+2) q) (compactColEquiv n q)).symm
end Spin10InstantonComplex
