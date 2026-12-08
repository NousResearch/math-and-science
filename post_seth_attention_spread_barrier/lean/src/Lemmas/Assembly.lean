import Lemmas.AmplifiedMatrix
import Lemmas.RankGap
import Lemmas.FinalConstants
theorem sb_embedding_barrier {m p d : ℕ} {Δ W : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d) (E : PostSethAttentionSpreadBarrier.SpreadBoundedGapEmbedding m p d Δ W) : (1/160:ℝ)*Real.sqrt (m:ℝ) ≤ Real.sqrt (W/Δ)*((p:ℝ)+1)*Real.log (2+(d:ℝ)/(Real.sqrt (W/Δ)*((p:ℝ)+1))) := by
  obtain ⟨k,S,hx,hu,hr,hg,hy,hn⟩ := sb_amplified_matrix hm E
  have hs : 1 ≤ Real.sqrt (W/Δ) := Real.one_le_sqrt.mpr ((one_le_div E.hΔ).2 E.hW)
  apply sb_final_constants hm hd (by simpa using mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ p+1)) hx hu
  have h := sb_rank_gap hm S hg hy hn
  have hc : (S.rank:ℝ) ≤ (2:ℝ)^p*((d+1+2*k).choose (2*k):ℝ) := by exact_mod_cast hr
  exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
