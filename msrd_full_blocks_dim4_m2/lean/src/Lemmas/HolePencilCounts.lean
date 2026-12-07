import Lemmas.HolePairBudget
open Finset

theorem srHolePencilRow {I K : Type} [Fintype I] (a b : I → K) (S : Finset I) (hs : ∀ i ∈ S, ∀ j ∈ S, a i = a j ∨ b i = b j) (i : I) (hi : i ∈ S) : S.card-1 ≤ ∑ j, SRhit a b i j := by
  classical
  calc
    S.card-1 = ∑ _j ∈ S.erase i, 1 := by simp [card_erase_of_mem hi]
    _ = ∑ j ∈ S.erase i, SRhit a b i j := by
      apply sum_congr rfl; intro j hj
      simp [SRhit,(ne_of_mem_erase hj).symm,hs i hi j (mem_of_mem_erase hj)]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem srHolePencilCounts {I K : Type} [Fintype I] (a b : I → K) (S : Finset I) (hs : ∀ i ∈ S, ∀ j ∈ S, a i = a j ∨ b i = b j) : S.card*(S.card-1) ≤ SRload a b := by
  calc
    _ = ∑ _i ∈ S, (S.card-1) := by simp
    _ ≤ ∑ i ∈ S, ∑ j, SRhit a b i j := sum_le_sum (srHolePencilRow a b S hs)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem srHoleSplitCounts {I K : Type} [Fintype I] (a b : I → K) (S : Finset I) [DecidableEq I] (hs : ∀ i ∈ S, ∀ j ∈ S, a i = a j ∨ b i = b j) (hc : ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, a i = a j ∨ b i = b j) : S.card*(S.card-1)+Sᶜ.card*(Sᶜ.card-1) ≤ SRload a b := by
  have sub (T : Finset I) (hT : ∀ i ∈ T, ∀ j ∈ T, a i=a j ∨ b i=b j) : T.card*(T.card-1) ≤ ∑ i ∈ T, ∑ j, SRhit a b i j := by
    simpa using sum_le_sum (srHolePencilRow a b T hT)
  have h := add_le_add (sub S hs) (sub Sᶜ hc)
  rw [← sum_union (disjoint_compl_right : Disjoint S Sᶜ)] at h
  exact h.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
