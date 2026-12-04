import Mathlib

namespace RendezvousKSets

structure DFA (n : ℕ) (α : Type) [Fintype α] where
  step : α → Fin n → Fin n

def applyWord {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) : List α → Fin n → Fin n
  | [], q => q
  | a :: w, q => applyWord A w (A.step a q)

def IsSynchronizing {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) : Prop :=
  ∃ (w : List α) (q₀ : Fin n), ∀ q : Fin n, applyWord A w q = q₀

def HasRendezvous {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) (k L : ℕ) : Prop :=
  ∃ (w : List α) (q : Fin n),
    w.length ≤ L ∧ k ≤ (Finset.univ.filter (fun x : Fin n => applyWord A w x = q)).card

theorem applyWord_append {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) (u v : List α) (q : Fin n) : applyWord A (u ++ v) q = applyWord A v (applyWord A u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (A.step a q)

end RendezvousKSets
