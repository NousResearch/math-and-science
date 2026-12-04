import Lemmas.AutomataBasics
import Lemmas.FranklPin
import Lemmas.SkewPairs
import Lemmas.Rdv5Jump

namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem frankl_pin (A : DFA n α) (h : IsSynchronizing A) (S : Finset (Fin n)) (hS : 2 ≤ S.card) : ∃ w : List α, w.length ≤ (n-S.card+2).choose 2 ∧ (S.image (applyWord A w)).card < S.card :=
  compress_of_skew A h S hS (fun {_ _} => skewPairBound)

theorem rdv5_le_rdv3_add (n : ℕ) (α : Type) [Fintype α] (A : DFA n α) (hn : 5 ≤ n) (h : IsSynchronizing A) (L : ℕ) (h3 : HasRendezvous A 3 L) : HasRendezvous A 5 (L + n.choose 2 + 6) :=
  jump_of_compression A hn (pair_merge_bound A h) (frankl_pin A h) L h3
end RendezvousKSets
