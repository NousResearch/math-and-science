import Lemmas.IcoBase
open scoped Classical
noncomputable section

theorem icoWeightedCutIdentity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Fin 3) (x : Fin n → ℝ) (r : ℝ) (hs : (∑ v, x v) = n) (he : ∀ v, (∑ w, if G.Adj v w then x w else 0) = r * x v) : (r - 2*n/3)*n + r*(∑ v, (x v-1)^2) + (∑ i, ((∑ v ∈ icoPart c i, x v) - n/3)^2) + (∑ v, ∑ w, if c w ≠ c v ∧ ¬G.Adj v w then x v*x w else 0) = ∑ v, ∑ w, if c w = c v ∧ G.Adj v w then x v*x w else 0 := by
  let S (i : Fin 3) := ∑ v ∈ icoPart c i, x v
  have hS : ∑ i, S i = n := (Finset.sum_fiberwise Finset.univ c x).trans hs
  have same : (∑ v, x v * S (c v)) = ∑ i, S i ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ c (fun v => x v * S (c v))]
    apply Finset.sum_congr rfl; intro i _; rw [pow_two]; change _ = (∑ v ∈ icoPart c i, x v) * S i
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v hv; rw [(Finset.mem_filter.mp hv).2]
  have diff : ∀ v, (∑ w, if c w ≠ c v then x w else 0) = n - S (c v) := by
    intro v; apply eq_sub_of_add_eq; rw [← hs]; dsimp [S, icoPart]; rw [Finset.sum_filter, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro w _; by_cases eq : c w = c v <;> simp [eq]
  have row (v : Fin n) : r * x v ^ 2 + (∑ w, if c w ≠ c v ∧ ¬G.Adj v w then x v*x w else 0) - (∑ w, if c w = c v ∧ G.Adj v w then x v*x w else 0) = x v * (n - S (c v)) := by
    rw [← diff, show r*x v^2 = x v*(r*x v) by ring, ← he]; simp only [Finset.mul_sum,mul_ite,mul_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro w _; by_cases h : c w = c v <;> by_cases a : G.Adj v w <;> simp [h,a]
  have count := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => row v)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, ← Finset.mul_sum, ← Finset.sum_mul, hs, same] at count
  have var : (∑ v, (x v-1)^2) = (∑ v, x v^2) - n := by
    simp_rw [show ∀ v, (x v - 1)^2 = x v^2 - 2*x v + 1 by intro; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; simp; ring
  have bal : (∑ i, (S i - n/3)^2) = (∑ i, S i^2) - (n:ℝ)^2/3 := by
    simp_rw [show ∀ i, (S i - n/3)^2 = S i^2 - (2*(n:ℝ)/3)*S i + ((n:ℝ)/3)^2 by intro; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS]; simp; ring
  change _ + (∑ i, (S i - n/3)^2) + _ = _
  rw [var,bal]; linarith only [count]
