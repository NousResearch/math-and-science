import Lemmas.LambertAlgebraicCubic
open PowerSeries

theorem V7.lambertDiscHasSum : ∃ r s : NNReal, 0<r ∧ 0<s ∧ ∃ g : ℕ → ℂ → ℂ, (∀ m q, ‖q‖ ≤ (r:ℝ) → HasSum (fun n => coeff n (coeff m (V7.Lambert.disc (1/12 : ℂ)))*q^n) (g m q)) ∧ (∀ q z : ℂ, ‖q‖ ≤ (r:ℝ) → ‖z‖ ≤ (s:ℝ) → HasSum (fun m => g m q*z^m) 0) := by
  rw [V7.Lambert.algebraicCubic]
  refine ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ => 0, ?_, ?_⟩
  · intro m q _; simp [hasSum_zero]
  · intro q z _ _; simp [hasSum_zero]
