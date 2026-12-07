import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped Classical

namespace SpectralWegner3Sqrt2

/-- Exact Rayleigh-quotient characterization of adjacency spectral radius `λ₁(G) ≤ r`
    for a finite simple graph `G` on `Fin n`. -/
noncomputable def SpectralRadiusLe {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℝ,
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) ≤
      r * ∑ u : Fin n, (x u) ^ 2

/-- The `k`-th distance power `G^k`: distinct vertices at graph distance `≤ k` are adjacent. -/
def graphPower {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite subset `C` of vertices is a clique in `G`. -/
def IsCliqueIn {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v

/-- A proper `c`-coloring of `G`. -/
def HasProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v

/-- Open Problem of Abiad, Coutinho, Kumar, Juliano, and Tait (arXiv:2610.13852, Oct 9, 2026,
    Conjecture 6.2 for `r ≤ 3 / √2`, explicitly posed at the end of Section 6):
    For every integer `k ≥ 1` and real `r` with `1 ≤ r ≤ 3 / √2`, `χ_λ(k, r) = ω_λ(k, r)`. -/
theorem spectral_wegner_3_over_sqrt2 :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (r : ℝ), 1 ≤ r → r ≤ 3 / Real.sqrt 2 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), SpectralRadiusLe G r →
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (C : Finset (Fin m)),
      SpectralRadiusLe H r ∧
      IsCliqueIn (graphPower H k) C ∧
      HasProperColoring (graphPower G k) C.card := by
  sorry

end SpectralWegner3Sqrt2
