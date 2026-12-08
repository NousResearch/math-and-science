import Lemmas.WitnessNodes

theorem sb_witness_moments {m : ℕ} (hm : 1 ≤ m) (f : Polynomial ℝ) (hf : f.natDegree < sbDegree m) : ∑ t ∈ Finset.range (m+1), sbRaw m t * f.eval (t:ℝ) = 0 := by
  obtain ⟨hc, hbound, -⟩ := sb_witness_nodes hm
  let v : ℕ → ℝ := fun i => i
  have hinj : Set.InjOn v (sbNodes m) := (Nat.cast_injective (R := ℝ)).injOn
  have hn : f.natDegree < (sbNodes m).card := by omega
  have hd : f.degree < ((sbNodes m).card : WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hn)
  have he := congrArg (fun p : Polynomial ℝ => p.coeff (sbDegree m)) (Lagrange.eq_interpolate hinj hd)
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hf] at he
  have hb (t : ℕ) (ht : t ∈ sbNodes m) : (Lagrange.basis (sbNodes m) v t).coeff (sbDegree m) = (∏ u ∈ (sbNodes m).erase t, (v t - v u))⁻¹ := by
    have hd' : (Lagrange.basis (sbNodes m) v t).natDegree = sbDegree m := by simp [Lagrange.natDegree_basis hinj ht, hc]
    rw [← hd', Polynomial.coeff_natDegree, Lagrange.leadingCoeff_basis hinj ht]
  have hs : sbNodes m ⊆ Finset.range (m+1) := fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound t ht))
  calc
    _ = ∑ t ∈ sbNodes m, sbRaw m t * f.eval (t:ℝ) := (Finset.sum_subset hs (fun t _ ht => by simp [sbRaw, ht])).symm
    _ = (-1:ℝ)^(sbDegree m) * ∑ t ∈ sbNodes m, f.eval (v t) * (Lagrange.basis (sbNodes m) v t).coeff (sbDegree m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [hb t ht]
      simp only [sbRaw, ite_eq_left ht, div_eq_mul_inv, v]
      ring
    _ = 0 := by rw [← he, mul_zero]
