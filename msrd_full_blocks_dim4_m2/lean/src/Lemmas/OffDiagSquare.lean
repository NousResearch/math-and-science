import Mathlib

/-- The product of a symmetric array with unit diagonal is a square. -/
theorem srOffDiagSquare {I K : Type} [Fintype I] [LinearOrder I] [CommMonoid K] (d : I → I → K) (ds : ∀ i j, d i j=d j i) (dd : ∀ i, d i i=1) : ∃ t, ∏ i, ∏ j, d i j=t*t := by
  classical
  let l (i j : I) := if i<j then d i j else 1
  have split (i j : I) : d i j=l i j*l j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [l,h,not_lt_of_ge h.le]
    · simp [l,dd]
    · simp [l,h,not_lt_of_ge h.le,ds i j]
  refine ⟨∏ i, ∏ j, l i j, ?_⟩
  simp_rw [split,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f:=fun i j => l j i)]
