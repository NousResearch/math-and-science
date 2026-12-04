import Lemmas.PartTwo
import Lemmas.PartThree

namespace RendezvousKSets

theorem main_theorem :
    (∀ (n : ℕ) (α : Type) [Fintype α] (A : DFA n α),
      5 ≤ n → IsSynchronizing A →
      ∀ L : ℕ, HasRendezvous A 3 L → HasRendezvous A 5 (L + n.choose 2 + 6)) ∧
    (∀ (n : ℕ) (α : Type) [Fintype α] (A : DFA n α),
      5 ≤ n → IsSynchronizing A →
      ∃ L : ℕ, HasRendezvous A 5 L ∧
        (L : ℝ) ≤ (5 - Real.sqrt 5) / 4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 6) ∧
    (∀ (n k : ℕ) (α : Type) [Fintype α] (A : DFA n α),
      3 ≤ k → k ≤ n → IsSynchronizing A →
      ∃ L : ℕ, HasRendezvous A k L ∧
        (L : ℝ) ≤ (8 - Real.sqrt 19) / 18 * ((k + 2 : ℝ) * (n : ℝ) ^ 2)
          + 3 * (k : ℝ) ^ 2 * (n : ℝ) + 3 * (k : ℝ) ^ 3) :=
  ⟨rdv5_le_rdv3_add, rdv5_combinatorial, rdv_general_bound⟩

end RendezvousKSets
