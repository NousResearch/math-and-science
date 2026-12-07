import Lemmas.SWCombGraph
open SimpleGraph SpectralWegner3Sqrt2
open scoped Classical

theorem swRayleighUpper {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℝ) (w : Fin n → ℝ) (pos : ∀ v, 0 < w v) (row : ∀ v, (∑ j, if G.Adj v j then w j else 0) ≤ z*w v) : SpectralRadiusLe G z := by
  intro x
  let E (i j : Fin n) : ℝ := if G.Adj i j then x i*x j else 0
  let A (i j : Fin n) : ℝ := (x i^2/w i)*(if G.Adj i j then w j else 0)
  have rp (i : Fin n) : (∑ j, A i j) ≤ z*x i^2 := by
    change (∑ j, (x i^2/w i)*_) ≤ _; rw [← Finset.mul_sum]
    calc
      _ ≤ (x i^2/w i)*(z*w i) := mul_le_mul_of_nonneg_left (row i) (div_nonneg (sq_nonneg _) (pos i).le)
      _ = _ := by field_simp [(pos i).ne']
  have p (i j : Fin n) : 2*E i j ≤ A i j+A j i := by
    by_cases h : G.Adj i j
    · simp only [A,E,ite_eq_left h,ite_eq_left h.symm]; field_simp [(pos i), (pos j)]; nlinarith only [sq_nonneg (x i*w j-x j*w i)]
    · have h' : ¬G.Adj j i := fun e => h e.symm; simp [A,E,h,h']
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => p i j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at H
  have tr : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  rw [tr] at H
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => rp i
  rw [← Finset.mul_sum] at hh
  change (∑ i, ∑ j, E i j) ≤ _; linarith
