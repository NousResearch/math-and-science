import Lemmas.SWCombUpper
open SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical

theorem swEdgeBudget {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℝ) (W : Fin n → Fin n → ℝ) (pos : ∀ i j, G.Adj i j → 0 < W i j) (inv : ∀ i j, G.Adj i j → W i j*W j i=1) (row : ∀ i, (∑ j, if G.Adj i j then W i j else 0) ≤ z) : SpectralRadiusLe G z := by
  intro x
  let E (i j : Fin n) : ℝ := if G.Adj i j then x i*x j else 0
  let A (i j : Fin n) : ℝ := x i^2*(if G.Adj i j then W i j else 0)
  have rp (i : Fin n) : (∑ j, A i j) ≤ z*x i^2 := by
    change (∑ j, x i^2*_) ≤ _; rw [← Finset.mul_sum,mul_comm z]; exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have p (i j : Fin n) : 2*E i j ≤ A i j+A j i := by
    by_cases h : G.Adj i j
    · simp only [A,E,ite_eq_left h,ite_eq_left h.symm]; apply (le_of_mul_le_mul_right _ (pos i j h) : _); nlinarith only [sq_nonneg (x i*W i j-x j),congrArg (fun t : ℝ => x j^2*t) (inv i j h)]
    · have h' : ¬G.Adj j i := fun e => h e.symm; simp [A,E,h,h']
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => p i j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at H
  have tr : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  rw [tr] at H
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => rp i
  rw [← Finset.mul_sum] at hh
  change (∑ i, ∑ j, E i j) ≤ _; linarith
