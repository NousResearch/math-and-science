import Lemmas.IcoBase

theorem icoCutQuadratic {n : ℕ} (c : Fin n → Fin 3) (x : Fin n → ℝ) : (∑ i, ∑ j, if c j ≠ c i then x i * x j else 0) ≤ 2 * (∑ i, x i)^2 / 3 := by
  classical
  let y (a : Fin 3) (i : Fin n) : ℝ := if c i = a then x i else 0
  let s (a : Fin 3) := ∑ i, y a i
  have splitx : (∑ i, x i) = s 0 + s 1 + s 2 := by
    simp only [s, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
    dsimp [y]; generalize c i = a; fin_cases a <;> simp
  have q : (∑ i, ∑ j, if c j ≠ c i then x i*x j else 0) = (∑ i, x i)^2 - (s 0)^2 - (s 1)^2 - (s 2)^2 := by
    simp only [pow_two, s, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    dsimp [y]; generalize c i = a; generalize c j = b
    fin_cases a <;> fin_cases b <;> norm_num <;> ring
  rw [q,splitx]; nlinarith [sq_nonneg (s 0-s 1),sq_nonneg (s 1-s 2),sq_nonneg (s 2-s 0)]
