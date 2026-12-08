import Mathlib
theorem sb_tensor_gram {A U : Type} [Fintype U] [DecidableEq A] (g : A → U → ℝ) (N : A → ℝ) (hg : ∀ a b, (∑ u, g a u*g b u) = if a=b then N a else 0) {m : ℕ} (a b : Fin m → A) : (∑ u : Fin m → U, (∏ j, g (a j) (u j))*(∏ j, g (b j) (u j))) = if a=b then ∏ j, N (a j) else 0 := by
  have h := Fintype.prod_sum (fun j u => g (a j) u*g (b j) u)
  simp only [Finset.prod_mul_distrib] at h
  rw [← h]; simp_rw [hg]; rw [Finset.prod_ite_zero]; simp [funext_iff]
