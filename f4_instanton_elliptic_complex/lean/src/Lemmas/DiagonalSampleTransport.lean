import Lemmas.DiagonalSampleModel
namespace F4InstantonComplex.FrameCert.Diag
private noncomputable def liftM {ι : Type*} (d : ι → ℝ) (M : Matrix ι ι ℤ) : Matrix ι ι ℝ := fun i j => (M i j : ℝ) * d j / d i
private theorem lmul {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (A B : Matrix ι ι ℤ) : liftM d (A*B) = liftM d A * liftM d B := by
  ext i j; simp only [liftM,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; field_simp [hd]
private theorem lsub {ι : Type*} (d : ι → ℝ) (A B : Matrix ι ι ℤ) : liftM d (A-B) = liftM d A - liftM d B := by ext i j; simp only [liftM,Matrix.sub_apply,Int.cast_sub]; ring
private theorem lscale {ι : Type*} (d : ι → ℝ) (a : ℤ) (A : Matrix ι ι ℤ) : liftM d (a • A) = (a:ℝ) • liftM d A := by ext i j; simp only [liftM,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]; ring
private theorem ltrace {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι ℤ) : (liftM d A).trace = A.trace := by simp [Matrix.trace,Matrix.diag,liftM,hd]
private theorem transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι ℤ) (a b : ℤ) (e : A*((a+b) • A - A*A) = (a*b) • A ∧ ((a+b) • A - A*A).trace = 8*a*b) : let C := liftM d A; let Y := C * (((a:ℝ)+b) • 1 - C); C*Y = ((a:ℝ)*b) • C ∧ Y.trace = 8*a*b := by
  dsimp only
  have eY : liftM d ((a+b) • A - A*A) = liftM d A * (((a:ℝ)+b) • 1 - liftM d A) := by rw [lsub,lscale,lmul d hd,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Int.cast_add]
  constructor
  · simpa only [lmul d hd,eY,lscale,Int.cast_mul] using congrArg (liftM d) e.1
  · rw [← eY,ltrace d hd,e.2]; push_cast; ring
attribute [local irreducible] sampleMat pencil
set_option maxHeartbeats 600000 in
theorem block_of_sample (h : Fin 32) (k : Fin 7) (hc : sampleOK h k) (he : ∀ i j : blockIx 2 h, pairScale i.val * blockMat h (pencil 1 (k.val : ℝ)) i j = (sampleMat h k i j : ℝ) * pairScale j.val) : blockTest 1 (k.val : ℝ) h := by
  classical
  let d := fun i : blockIx 2 h => pairScale i.val
  have hd (i) : d i ≠ 0 := (mul_pos (scale_pos _) (scale_pos _)).ne'
  have eqC : blockMat h (pencil 1 (k.val:ℝ)) = liftM d (sampleMat h k) := by ext i j; apply (eq_div_iff (hd i)).mpr; rw [mul_comm]; exact he i j
  simp only [blockTest,eqC,one_pow]
  unfold sampleOK at hc
  by_cases e : h.val=0
  · simp only [e,ite_true] at hc ⊢; rw [hc]; ext i j; simp [liftM]
  · simp only [e,ite_false] at hc ⊢
    have ht := transfer d hd (sampleMat h k) (sampleA h k) (sampleB h k) hc
    simp only [sampleA,sampleB,Int.cast_ite,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,Int.cast_one,Int.cast_natCast] at ht
    exact ht
end F4InstantonComplex.FrameCert.Diag
