import Lemmas.IcoBase
theorem icoCompleteSquare {a b t : ℝ} (ha : 0 < a) : 2*b*t-a*t^2 ≤ b^2/a := by
  apply (le_div_iff₀ ha).2
  nlinarith [sq_nonneg (a*t-b)]
