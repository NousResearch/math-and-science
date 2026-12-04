import Mathlib
namespace V7
theorem correlationHit {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] (S : Finset ι) (G : Finset F) (c : ι → F) (target : ι → ℕ) (hS : S.Nonempty) (hfib : ∀ i ∈ S, (S.filter (fun j => c j=c i)).card ≤ 4) (hsize : 16*Fintype.card F ≤ S.card*G.card) (hcount : ∀ i ∈ S, (target i : ℤ) = (G.card : ℤ)+∑ b ∈ G, quadraticChar F (b+c i)) (hcorr : ∀ x y : F, (∑ b : F, quadraticChar F (b+x)*quadraticChar F (b+y)) = (if x=y then (Fintype.card F : ℤ) else 0)-1) : ∃ i ∈ S, G.card ≤ 2*target i := by
  classical
  let f (b : F) := ∑ i ∈ S, quadraticChar F (b+c i)
  have hv : (∑ b : F, (f b)^2) ≤ (S.card : ℤ)*(4*Fintype.card F) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ b : F, quadraticChar F (b+c i)*quadraticChar F (b+c j) := by
        simp only [f, sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ ≤ ∑ _i ∈ S, 4*(Fintype.card F : ℤ) := by
        apply Finset.sum_le_sum; intro i hi
        calc
          _ ≤ ∑ j ∈ S, (if c j=c i then (1:ℤ) else 0)*(Fintype.card F : ℤ) := by
            apply Finset.sum_le_sum; intro j _; rw [hcorr]
            by_cases e : c j = c i
            · simp [e]
            · simp [e,Ne.symm e]
          _ = ((S.filter (fun j => c j=c i)).card : ℤ)*Fintype.card F := by rw [← Finset.sum_mul, Finset.card_filter, Nat.cast_sum]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hfib i hi) (by positivity)
      _ = _ := by simp
  have vu : (∑ b ∈ G, (f b)^2) ≤ ∑ b : F, (f b)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℤ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
  have H := cs.trans (mul_le_mul_of_nonneg_left (vu.trans hv) (Nat.cast_nonneg G.card))
  have hs : (16:ℤ)*Fintype.card F ≤ S.card*G.card := by exact_mod_cast hsize
  have hnn : 0 ≤ (S.card : ℤ)*G.card := by positivity
  have hsq : 4*(∑ b ∈ G, f b)^2 ≤ ((S.card : ℤ)*G.card)^2 := by
    nlinarith only [H, mul_nonneg hnn (sub_nonneg.mpr hs)]
  by_contra! hnone
  have hlt : (∑ i ∈ S, 2*(target i : ℤ)) < ∑ _i ∈ S, (G.card : ℤ) := Finset.sum_lt_sum_of_nonempty hS (fun i hi => by exact_mod_cast hnone i hi)
  have he : (∑ i ∈ S, 2*(target i : ℤ)) = 2*((S.card : ℤ)*G.card + ∑ b ∈ G, f b) := by
    rw [← Finset.mul_sum]; congr 1
    calc
      _ = ∑ i ∈ S, ((G.card : ℤ)+∑ b ∈ G, quadraticChar F (b+c i)) := Finset.sum_congr rfl hcount
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := G)]; simp [f]
  rw [he, Finset.sum_const, nsmul_eq_mul] at hlt
  have h1 : 0 < -2*(∑ b ∈ G,f b)-(S.card:ℤ)*G.card := by linarith only [hlt]
  have h2 : 0 < -2*(∑ b ∈ G,f b)+(S.card:ℤ)*G.card := by linarith only [h1,hnn]
  nlinarith only [hsq, mul_pos h1 h2]
end V7
