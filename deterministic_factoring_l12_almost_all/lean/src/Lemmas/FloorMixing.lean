import Mathlib

theorem V7.missedMass {G : Type*} [Fintype G] (f : G → ℝ) (η lam : ℝ) (hη : 0 < η) (hvar : (∑ z : G, (f z - η)^2) ≤ (Fintype.card G : ℝ)*lam^2*η*(1-η)) : ((Finset.univ.filter (fun z => f z = 0)).card : ℝ)*η ≤ (Fintype.card G : ℝ)*lam^2*(1-η) := by
  let S := Finset.univ.filter (fun z => f z = 0)
  change (S.card : ℝ)*η ≤ _
  apply (mul_le_mul_iff_left₀ hη).mp
  calc
    (S.card : ℝ)*η*η = ∑ _z ∈ S, η^2 := by simp [pow_two, mul_assoc]
    _ = ∑ z ∈ S, (f z - η)^2 := Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_filter.mp hz).2]
    _ ≤ ∑ z : G, (f z - η)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
    _ ≤ _ := hvar.trans_eq (by ring)
