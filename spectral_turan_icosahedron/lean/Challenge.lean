import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SpectralTuranIcosahedron

/-- Adjacent pairs of the regular icosahedron `I¹²` on `Fin 12`:
    vertex `0` (north pole), `1..5` (upper pentagon), `6..10` (lower pentagon), `11` (south pole). -/
def icosaAdj (a b : Fin 12) : Bool :=
  let i := a.val; let j := b.val
  let u := min i j; let v := max i j
  (u == 0 && 1 ≤ v && v ≤ 5) ||
  (1 ≤ u && u ≤ 5 && 1 ≤ v && v ≤ 5 && (v - u == 1 || v - u == 4)) ||
  (6 ≤ u && u ≤ 10 && v == 11) ||
  (6 ≤ u && u ≤ 10 && 6 ≤ v && v ≤ 10 && (v - u == 1 || v - u == 4)) ||
  (1 ≤ u && u ≤ 5 && 6 ≤ v && v ≤ 10 && (v == u + 5 || v == (u % 5) + 6))

/-- Regular icosahedron graph `I¹²` on `Fin 12` (12 vertices, 5-regular, 30 edges,
    every open neighborhood is a 5-cycle `C₅`). -/
def icosahedronGraph : SimpleGraph (Fin 12) where
  Adj a b := a ≠ b ∧ icosaAdj a b = true
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa [icosaAdj, min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` contains a subgraph isomorphic to `I¹²`. -/
def ContainsIcosahedron {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin 12 → Fin n, Function.Injective f ∧
    ∀ a b : Fin 12, icosahedronGraph.Adj a b → G.Adj (f a) (f b)

/-- Simonovits' (1974) unique edge-extremal `I¹²`-free graph `K₂ ∨ T(n-2, 3)` on `Fin n` (for `n ≥ 2`). -/
def extremalIcosa (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ (u.val - 2) % 3 ≠ (v.val - 2) % 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency quadratic form `xᵀ A_G x`. -/
noncomputable def quadForm {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0

/-- Squared Euclidean norm `‖x‖²`. -/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, (x u) ^ 2

/-- Open Problem of Fang, Goryainov, Krotov, Lin, and Zhai (arXiv:2508.12070v3, Oct 25, 2026, §6):
    Determine `SPEX(n, I¹²)` for the regular icosahedron `I¹²`. Tests whether `I¹²` is
    spectral-consistent with Simonovits' unique edge-extremal graph `K₂ ∨ T(n-2, 3)`.
    Either a proof OR a formal counterexample (proving `I¹²` is not spectral-consistent) settles it! -/
theorem icosahedron_spectral_turan :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n), ¬ ContainsIcosahedron G →
      ∀ x : Fin n → ℝ, ∃ y : Fin n → ℝ,
        0 < normSq y ∧ quadForm G x * normSq y ≤ quadForm (extremalIcosa n) y * normSq x := by
  sorry

end SpectralTuranIcosahedron
