import Lemmas.LefschetzPairAdjoint
namespace CartanClassicalInstantonSymbols
theorem cii_lefschetz_injective {q k : ℕ} (hk : k < q) (f : CiiWord q → ℝ) (hf : ∀ x, ciiDegree x ≠ k → f x = 0) (hL : ciiL f = 0) : f = 0 := by
  have hComm : -(ciiL (ciiC f)) = ((q:ℝ)-k) • f := by
    funext x
    have H := cii_pair_commutator f x
    rw [hL] at H
    have hz : ciiC (0 : CiiWord q → ℝ) x = 0 := by simp [ciiC,ciiLower]
    rw [hz,zero_sub] at H
    by_cases h : ciiDegree x = k
    · simpa [h,smul_eq_mul] using H
    · simpa [hf x h,smul_eq_mul] using H
  have h := congrArg (fun g => dotProduct g f) hComm
  simp only [neg_dotProduct,cii_pair_adjoint,smul_dotProduct,smul_eq_mul] at h
  have hnng (g : CiiWord q → ℝ) : 0 ≤ dotProduct g g := Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i))
  have hpos : (0:ℝ) < q-k := by exact_mod_cast (show (0:ℤ) < (q:ℤ)-k by omega)
  apply dotProduct_self_eq_zero.mp
  by_contra hn
  have hfn : 0 < dotProduct f f := lt_of_le_of_ne (hnng _) (Ne.symm hn)
  linarith [mul_pos hpos hfn, hnng (ciiC f)]
end CartanClassicalInstantonSymbols
