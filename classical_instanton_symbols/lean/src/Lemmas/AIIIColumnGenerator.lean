import Lemmas.AIIICommutingFrames
import Lemmas.PairShuffle
namespace CartanClassicalInstantonSymbols
private def colT {p q : ℕ} (j : Fin q) :
    (Fin p × Fin q × Fin 2 → ℝ) →ₗ[ℝ] (Fin p × Fin q × Fin 2 → ℝ) where
  toFun x t := if t.2.1 = j then if t.2.2 = 0 then -x (t.1,j,1) else x (t.1,j,0) else 0
  map_add' x y := by ext t; dsimp; split_ifs <;> simp [add_comm]
  map_smul' c x := by ext t; dsimp; split_ifs <;> simp

private theorem colT_dot {p q : ℕ} (j : Fin q) (u v : Fin p × Fin q × Fin 2 → ℝ) :
    dotProduct (colT j u) v = ∑ i, (u (i,j,0) * v (i,j,1) - u (i,j,1) * v (i,j,0)) := by
  classical
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [colT]; ring
  · intro b _ hbj; simp [colT, hbj]
  · simp

private theorem colT_skew {p q : ℕ} (j : Fin q) (u v : Fin p × Fin q × Fin 2 → ℝ) :
    dotProduct (colT j u) v = -dotProduct u (colT j v) := by
  rw [dotProduct_comm u, colT_dot, colT_dot, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem aiii_column_generator (p q : ℕ) (j : Fin q) : (∑ i : Fin p, wedge1 (Pi.single (i,j,(0:Fin 2)) (1:ℝ)) (covec (Pi.single (i,j,(1:Fin 2)) 1))) ∈ K_AIII p q := by
  classical
  apply Submodule.subset_span
  refine ⟨colT j, colT_skew j, ?_, 0, Matrix.single j j (-Complex.I), by simp, ?_, ?_⟩
  · ext v
    change (∑ i : Fin p, wedge1 _ (covec _)) v = dotProduct (colT j (v 0)) (v 1)
    simp [colT_dot, wedge_pair_apply, single_dotProduct, mul_comm]
  · simp [Matrix.conjTranspose_single, Matrix.single_neg]
  · intro X a b
    by_cases h : b = j
    · subst b; simp [colT, Matrix.single_apply, mul_ite]
    · simp [colT, h, Ne.symm h]
end CartanClassicalInstantonSymbols
