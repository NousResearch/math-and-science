import Lemmas.Assembly
namespace PostSethAttentionSpreadBarrier
theorem spread_bounded_gap_embedding_barrier :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m p d : ℕ) (Δ W : ℝ), 1 ≤ m → 1 ≤ d →
        Nonempty (SpreadBoundedGapEmbedding m p d Δ W) →
        c * Real.sqrt (m : ℝ) ≤ Real.sqrt (W / Δ) * ((p : ℝ) + 1) * Real.log (2 + (d : ℝ) / (Real.sqrt (W / Δ) * ((p : ℝ) + 1))) := by
  refine ⟨1/160, by norm_num, ?_⟩
  rintro m p d Δ W hm hd ⟨E⟩
  exact sb_embedding_barrier hm hd E
end PostSethAttentionSpreadBarrier
