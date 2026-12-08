import Lemmas.QuarticSmallRepsEnum
import Lemmas.QuarticSwapRank
namespace E8So16InstantonComplex
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
private abbrev W : Weight 4 := ![2,2,2,2,2,2,0,0]
private def n (d : Bool) : ℕ := if d then 15 else 16
private theorem width : ∀ d, (smallRepCols d W).length = n d := by decide +kernel
private def ix (d : Bool) (a : ℕ) : Fin 128 := Fin.ofNat 128 (a + d.toNat)
private def iy (d : Bool) (a : ℕ) : Fin 128 := Fin.ofNat 128 (31-(a+d.toNat))
private def edge (j : ℕ) : ℕ × ℕ := if j=0 then (0,1) else if j=1 then (1,2) else if j=2 then (0,2) else (0,j)
private def rr (d : Bool) (j : Fin (n d)) : Fin 4 → Fin 128 := let (a,b) := edge j.val; ![ix d a,ix d b,iy d b,iy d a]
variable (d : Bool) (j : Fin (n d))
private def c0 : QuarticColumn := (⟨(ix d j.val,iy d j.val),(by decide +kernel : ∀ d (j : Fin (n d)), ix d j.val < iy d j.val) d j⟩,118)
private def c : QuarticFiber W := ⟨c0 d j,(by decide +kernel : ∀ d j, quarticColWeight (c0 d j) = W) d j⟩
private def t : IncTuple 4 := ⟨rr d j,Fin.strictMono_iff_lt_succ.mpr ((by decide +kernel : ∀ d j (k : Fin 3), rr d j k.castSucc < rr d j k.succ) d j)⟩
private def r : QuarticRow d W := ⟨t d j,(by decide +kernel : ∀ d j, quarticKeep d W (t d j)) d j⟩
private def sign (d : Bool) (a : ℕ) := quarticRelZ 118 (ix d a) (iy d a)
private def co (j k : ℕ) : ℤ :=
  if j=0 then (if k=0 ∨ k=2 then 1 else if k=1 then -1 else 0)
  else if j=1 then (if k=0 ∨ k=1 then 1 else if k=2 then -1 else 0)
  else if j=2 then (if k=1 ∨ k=2 then 1 else if k=0 then -1 else 0)
  else if k=j then 2 else if k=1 then 1 else if k=0 ∨ k=2 then -1 else 0
private def L (d : Bool) : Matrix (Fin (n d)) (Fin (n d)) ℤ := fun i j => let (a,b) := edge j.val; co i.val j.val * sign d i.val * sign d a * sign d b
private def Z (d : Bool) := (quarticBlockZ d W).submatrix (r d) (c d)
private theorem checkI : ∀ d (i j : Fin (n d)), (L d * Z d) i j = if i=j then 2 else 0 := by decide +kernel
theorem srMinorLeft {m R C : Type} [Fintype m] [DecidableEq m] [Fintype C] (A : Matrix R C ℤ) (r : m → R) (c : m → C) (L : Matrix m m ℤ) (k : ℤ) (hk : k ≠ 0) (h : ∀ i j, (L * A.submatrix r c) i j = if i=j then k else 0) : Fintype.card m ≤ (A.map (Int.cast : ℤ → ℂ)).rank := by
  classical
  let B := (A.map (Int.cast : ℤ → ℂ)).submatrix r c
  let U := L.map (Int.cast : ℤ → ℂ)
  have he : U * B = Matrix.diagonal (fun _ : m => (k : ℂ)) := by
    ext i j; simp only [U,B,Matrix.mul_apply,Matrix.map_apply,Matrix.submatrix_apply,Matrix.diagonal_apply]
    have hh := congrArg (Int.cast : ℤ → ℂ) (h i j)
    simpa [Matrix.mul_apply,Matrix.submatrix_apply,apply_ite] using hh
  have hl := (U.rank_mul_le_right B).trans ((A.map (Int.cast : ℤ → ℂ)).rank_submatrix_le r c)
  rw [he,Matrix.rank_diagonal] at hl; simpa [hk] using hl
theorem quartic_small_sixteen (d : Bool) : qRank d (![2,2,2,2,2,2,0,0] : Weight 4) = if d then 15 else 16 := by
  change qRank d W = n d
  exact le_antisymm ((smallRep_rank_le d W).trans_eq (width d)) ((Fintype.card_fin _).ge.trans (srMinorLeft _ (r d) (c d) (L d) 2 (by decide) (checkI d)))
end E8So16InstantonComplex
