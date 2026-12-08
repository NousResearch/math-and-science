import Mathlib

namespace PostSethAttentionSpreadBarrier

/-- Two Boolean vectors of length `D` are disjoint if they share no `true` coordinate. -/
def DisjointVec {D : ℕ} (a b : Fin D → Bool) : Prop :=
  ∀ i : Fin D, !(a i && b i) = true

/-- A `(4m, p, d, Δ, W)` spread-bounded gap embedding of `DISJ_{4m}` (with no Euclidean norm
bound on `q` or `k`), corresponding to Open Problem 3 (`prob:spread`) of Xiaoyu Li's
"Fast Attention after SETH" (`hexagon:2611.00132v1`). -/
structure SpreadBoundedGapEmbedding (m p d : ℕ) (Δ W : ℝ) where
  q : (Fin p → Bool) → (Fin (4 * m) → Bool) → (Fin d → ℝ)
  k : (Fin p → Bool) → (Fin (4 * m) → Bool) → (Fin d → ℝ)
  h : (Fin p → Bool) → (Fin (4 * m) → Bool) → ℝ
  hΔ : 0 < Δ
  hW : Δ ≤ W
  h_yes : ∀ a b, DisjointVec a b →
    ∃ μ, h μ a ≤ ∑ i : Fin d, q μ a i * k μ b i
  h_no : ∀ μ a b, ¬ DisjointVec a b →
    ∑ i : Fin d, q μ a i * k μ b i ≤ h μ a - Δ
  h_spread : ∀ μ a b₁ b₂,
    (∑ i : Fin d, q μ a i * k μ b₁ i) - (∑ i : Fin d, q μ a i * k μ b₂ i) ≤ W

/-- Unconditional spread-bounded gap-embedding barrier for Disjointness:
there exists an absolute constant `c > 0` such that every `(4m, p, d, Δ, W)`
spread-bounded gap embedding of `DISJ_{4m}` (with `m ≥ 1`, `d ≥ 1`) satisfies
`c * √m ≤ √(W/Δ) * (p + 1) * log(2 + d / (√(W/Δ) * (p + 1)))`. -/
theorem spread_bounded_gap_embedding_barrier :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m p d : ℕ) (Δ W : ℝ), 1 ≤ m → 1 ≤ d →
        Nonempty (SpreadBoundedGapEmbedding m p d Δ W) →
        c * Real.sqrt (m : ℝ) ≤
          Real.sqrt (W / Δ) * ((p : ℝ) + 1) *
            Real.log (2 + (d : ℝ) / (Real.sqrt (W / Δ) * ((p : ℝ) + 1))) := by
  sorry

end PostSethAttentionSpreadBarrier
