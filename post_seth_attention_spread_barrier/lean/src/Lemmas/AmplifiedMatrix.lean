import Lemmas.RowClamp
import Lemmas.Amplifier
import Lemmas.SeparatedRank
theorem sb_amplified_matrix {m p d : ℕ} {Δ W : ℝ} (hm : 1 ≤ m) (E : PostSethAttentionSpreadBarrier.SpreadBoundedGapEmbedding m p d Δ W) : ∃ (k : ℕ) (S : Matrix (SBRow m) (SBCol m) ℝ), let X := Real.sqrt (W/Δ) * ((p:ℝ)+1); X ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*X ∧ S.rank ≤ 2^p * (d+1+2*k).choose (2*k) ∧ (∀ u v, 0 ≤ S u v ∧ S u v ≤ (36:ℝ)^k/4) ∧ (∀ u v, sbBits u v = (fun _ => false) → 1 ≤ S u v) ∧ (∀ u v, sbBits u v ≠ (fun _ => false) → S u v ≤ 1/4) := by
  classical
  obtain ⟨A,B,hb,hy,hn⟩ := sb_row_clamp hm E
  have hR : 1 ≤ W/Δ := (one_le_div E.hΔ).2 E.hW
  obtain ⟨k,Q,hk,hu,hdeg,hG,hN,hY⟩ := sb_amplifier p hR
  let Y := fun μ u v => ∑ i, A μ u i * B μ v i
  let S : Matrix (SBRow m) (SBCol m) ℝ := fun u v => ∑ μ, Q.eval (Y μ u v)
  have hc : Fintype.card (SBCube p) = 2^p := by simp [SBCube]
  have hG' (μ u v) := hG (Y μ u v) (hb μ u v).1 (hb μ u v).2
  refine ⟨k, S, hk, hu, ?_, ?_, ?_, ?_⟩
  · simpa only [hc] using sb_polynomial_rank A B Q hdeg
  · intro u v
    refine ⟨Finset.sum_nonneg (fun μ _ => (hG' μ u v).1), ?_⟩
    calc S u v ≤ ∑ _μ : SBCube p, (36:ℝ)^k/(4*2^p) := Finset.sum_le_sum fun μ _ => (hG' μ u v).2
         _ = _ := by simp [hc]; field_simp
  · intro u v h
    obtain ⟨μ,hμ⟩ := hy u v h
    exact (hY _ hμ (hb μ u v).2).trans (Finset.single_le_sum (f:=fun μ => Q.eval (Y μ u v)) (fun μ _ => (hG' μ u v).1) (Finset.mem_univ μ))
  · intro u v h
    calc S u v ≤ ∑ _μ : SBCube p, 1/(4*(2:ℝ)^p) := Finset.sum_le_sum fun μ _ => hN _ (hb μ u v).1 (hn μ u v h)
         _ = _ := by simp [hc]
