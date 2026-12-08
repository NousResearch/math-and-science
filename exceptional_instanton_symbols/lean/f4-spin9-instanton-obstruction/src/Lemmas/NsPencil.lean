import Lemmas.NsBlocks
namespace F4Spin9InstantonObstruction.NsBlocks
noncomputable section
def total (w : Fin 36 → ℝ) (r c : Fin 16) := ∑ g, w g * (entry g r c : ℝ)
private def cols {R : Type} [Neg R] (z : Fin 8 → R) : Matrix (Fin 8) (Fin 3) R := Matrix.of fun r c => ![z, ![-z 1,z 0,z 3,-z 2,z 5,-z 4,-z 7,z 6], ![-z 2,-z 3,z 0,z 1,z 6,z 7,-z 4,-z 5]] c r
private def ix (j : Fin 3) : Fin 8 := j.castLE (by decide)
private theorem mixed_total (w : Fin 36 → ℝ) (r c : Fin 8) : total w (lo r) (hi c) = (sgn r c : ℝ) * total w (lo (flip r c)) (hi 0) := by
  unfold total; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
  rw [mixed_check g r c, Int.cast_mul, mul_left_comm]
private theorem three (z : Fin 8 → ℝ) (r : Fin 8) (c : Fin 3) : (sgn r (ix c) : ℝ) * z (flip r (ix c)) = cols z r c := by
  fin_cases c <;> fin_cases r <;> first | (change ((1 : ℤ) : ℝ) * _ = _; rw [Int.cast_one, one_mul]; rfl) | (change ((-1 : ℤ) : ℝ) * _ = _; rw [Int.cast_neg,Int.cast_one,neg_one_mul]; rfl)
private theorem gram (z : Fin 8 → ℝ) : (cols z).transpose * cols z = Matrix.diagonal (fun _ => ∑ r : Fin 8, z r ^ 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal, cols, Fin.sum_univ_succ] <;> ring
private theorem low_rank (x y : Fin 8 → ℝ) (v w : Fin 3 → ℝ) (M : Matrix (Fin 8) (Fin 3) ℝ) (h : ∀ i j, M i j = x i * w j - v j * y i) : M.rank ≤ 2 := by
  let A : Matrix (Fin 8) (Fin 2) ℝ := Matrix.of fun i => ![x i, -y i]
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![w,v]
  have hh : M = A * B := by ext i j; rw [h]; simp [Matrix.mul_apply, A,B,Fin.sum_univ_two]; ring
  rw [hh]; exact (Matrix.rank_mul_le_left ..).trans (by simpa using Matrix.rank_le_card_width A)
theorem mixed_zero (w : Fin 36 → ℝ) (x y : Fin 16 → ℝ) (D : ∀ r c, total w (lo r) (hi c) = x (lo r) * y (hi c) - x (hi c) * y (lo r)) : ∀ r c, total w (lo r) (hi c) = 0 := by
  let z := fun u => total w (lo u) (hi 0)
  have hr : (cols z).rank ≤ 2 := low_rank (x ∘ lo) (y ∘ lo) (x ∘ hi ∘ ix) (y ∘ hi ∘ ix) _ (by
    intro i j; rw [← three]; exact (mixed_total w i (ix j)).symm.trans (D i (ix j)))
  have S : ∑ r : Fin 8, z r ^ 2 = 0 := by
    by_contra hn
    have bound := (Matrix.rank_mul_le_right (cols z).transpose (cols z)).trans hr
    rw [gram, Matrix.rank_diagonal] at bound
    simp [hn] at bound
  have hz : ∀ r, z r = 0 := by
    intro r; have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp S r (Finset.mem_univ _); simpa using h
  intro r c; rw [mixed_total]; change (sgn r c : ℝ) * z (flip r c) = 0
  rw [hz, mul_zero]
theorem transfer (w : Fin 36 → ℝ) (b : Bool) (hz : ∀ r c, total w (side b r) (side b c) = 0) : ∀ r c, total w (side (!b) r) (side (!b) c) = 0 := by
  intro r c
  let d := flip r c
  let f := fun u => flip u d
  let a := fun u => (octLeft d u (f u) : ℝ)
  let s := (sgn r c : ℝ)
  have he (g : Fin 36) : (4 : ℝ) * entry g (side (!b) r) (side (!b) c) = 4 * entry g (side b r) (side b c) - s * ∑ u, a u * entry g (side b u) (side b (f u)) := by
    dsimp only [s, a, f, d]; exact_mod_cast block_check g b r c
  have H : 4 * total w (side (!b) r) (side (!b) c) = 4 * total w (side b r) (side b c) - s * ∑ u, a u * total w (side b u) (side b (f u)) := by
    unfold total
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun u g => s * (a u * (w g * (entry g (side b u) (side b (f u)) : ℝ)))), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro g _
    have he' := congrArg (w g * ·) (he g)
    simpa only [mul_sub, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using he'
  simp [hz] at H
  exact H
end
end F4Spin9InstantonObstruction.NsBlocks
