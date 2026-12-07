import Lemmas.BlockQuotient

theorem srTwoMissing (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) {a b : Fin (Fintype.card F)} (hab : a ≠ b) : ∃ p r, p ≠ r ∧ (Set.range (srQuotientMarkEmbedding U h hab))ᶜ = {p,r} := by
  classical
  apply Set.ncard_eq_two.mp
  rw [Set.ncard_compl, Set.ncard_range_of_injective (srQuotientMarkEmbedding U h hab).injective]
  have cp (k : Type) [Field k] [Fintype k] (V : Type) [AddCommGroup V] [Module k V] (d : Module.finrank k V = 2) : Nat.card (Projectivization k V) = Fintype.card k + 1 := by
    rw [Projectivization.card_of_finrank k V d]; simp [Finset.sum_range_succ, Nat.card_eq_fintype_card, add_comm]
  have ci : Fintype.card {k : Fin (Fintype.card F) // k ≠ a} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl fun k : Fin (Fintype.card F) => k = a]; simp
  rw [cp K _ (srQuotientDim U h hab), Module.card_eq_pow_finrank (K := F) (V := K), hd, Nat.card_sigma]
  simp only [cp F _ (h.1 _), Finset.sum_const, Finset.card_univ, smul_eq_mul, ci]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F from Fintype.card_pos)
  rw [hk]; simp; have : (1+k)^2+1 = k*(1+k+1)+2 := by ring
  omega
