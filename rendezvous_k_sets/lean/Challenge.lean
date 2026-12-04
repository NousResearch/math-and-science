import Mathlib

namespace RendezvousKSets

/-- A complete deterministic finite automaton on `n` states (`Fin n`) with finite alphabet `α`. -/
structure DFA (n : ℕ) (α : Type) [Fintype α] where
  step : α → Fin n → Fin n

/-- Action of a word `w : List α` on a state `q : Fin n` (letters applied left to right). -/
def applyWord {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) : List α → Fin n → Fin n
  | [], q => q
  | a :: w, q => applyWord A w (A.step a q)

/-- `A` is synchronizing if some word maps all states to a single state. -/
def IsSynchronizing {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) : Prop :=
  ∃ (w : List α) (q₀ : Fin n), ∀ q : Fin n, applyWord A w q = q₀

/-- `HasRendezvous A k L` means there exists a word `w` of length at most `L` and a state `q`
    whose preimage under `w` has cardinality at least `k`. -/
def HasRendezvous {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) (k L : ℕ) : Prop :=
  ∃ (w : List α) (q : Fin n),
    w.length ≤ L ∧ k ≤ (Finset.univ.filter (fun x : Fin n => applyWord A w x = q)).card

/-- Main Theorem — Unconditional `k`-set rendezvous bounds for all synchronizing DFAs:
    1. **Relative 5-to-3 jump:** For every synchronizing `n`-state DFA (`n ≥ 5`),
       `rdv(5, A) ≤ rdv(3, A) + n.choose 2 + 6`. Combined with Gonze–Jungers (2016)
       `rdv(3, n) ≤ ((√5 - 1)/8) n² + O(n)`, this yields `rdv(5, n) ≤ ((3 + √5)/8) n² + O(n)`
       (`≈ 0.6545 n²`), improving Behague–Johnson (EJC 2022, Thm. 7: `≈ 0.7975 n²`).
    2. **Self-contained combinatorial 5-set bound:** For every synchronizing `n`-state DFA
       (`n ≥ 5`), `rdv(5, A) ≤ ((5 - √5)/4) n² + 2 n + 6` (`≈ 0.6910 n²`), improving
       Behague–Johnson Thm. 7 unconditionally from first principles.
    3. **General `k`-set asymptotic record:** For every synchronizing `n`-state DFA and all
       `3 ≤ k ≤ n`, `rdv(k, A) ≤ ((8 - √19)/18) (k + 2) n² + 3 k² n + 3 k³`, giving
       `limsup_{k → ∞} limsup_{n → ∞} rdv(k, n) / (k n²) ≤ (8 - √19)/18 ≈ 0.202283`,
       improving Behague–Johnson Thm. 3 (`0.25`) by `19.1%`. -/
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
          + 3 * (k : ℝ) ^ 2 * (n : ℝ) + 3 * (k : ℝ) ^ 3) := by
  sorry

end RendezvousKSets
