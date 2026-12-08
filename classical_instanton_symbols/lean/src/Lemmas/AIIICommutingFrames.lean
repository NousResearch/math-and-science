import Lemmas.SymbolDefinitions
namespace CartanClassicalInstantonSymbols

def aiiiMatrix {p q : ℕ} (X : Fin p × Fin q × Fin 2 → ℝ) : Matrix (Fin p) (Fin q) ℂ := fun i j => ⟨X (i,j,0), X (i,j,1)⟩

theorem aiii_dot_trace {p q : ℕ} (U V : Fin p × Fin q × Fin 2 → ℝ) :
    dotProduct U V = (aiiiMatrix U * (aiiiMatrix V).conjTranspose).trace.re := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re, aiiiMatrix]

theorem aiii_frame_annihilates (p q : ℕ) (X Y : Fin p × Fin q × Fin 2 → ℝ) (h₁ : aiiiMatrix X * (aiiiMatrix Y).conjTranspose = 0) (h₂ : (aiiiMatrix Y).conjTranspose * aiiiMatrix X = 0) (ω : Alt (Fin p × Fin q × Fin 2) 2) (hω : ω ∈ K_AIII p q) : ω ![X,Y] = 0 := by
  classical
  unfold K_AIII at hω
  induction hω using Submodule.span_induction with
  | mem ω h =>
    rcases h with ⟨T, hs, rfl, A, B, _, _, hT⟩
    have hact : aiiiMatrix (T X) = A * aiiiMatrix X - aiiiMatrix X * B := by
      apply Matrix.ext
      intro i j
      exact Complex.ext (hT X i j).1 (hT X i j).2
    change dotProduct (T X) Y = 0
    rw [aiii_dot_trace, hact, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_assoc A, h₁, Matrix.trace_mul_cycle (aiiiMatrix X) B, h₂]
    simp
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]
end CartanClassicalInstantonSymbols
