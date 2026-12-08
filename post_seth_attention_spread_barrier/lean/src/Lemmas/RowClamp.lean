import Lemmas.BlockDomain

theorem sb_row_clamp {m p d : ℕ} {Δ W : ℝ} (hm : 1 ≤ m) (E : PostSethAttentionSpreadBarrier.SpreadBoundedGapEmbedding m p d Δ W) : ∃ (A : SBCube p → SBRow m → Fin (d+1) → ℝ) (B : SBCube p → SBCol m → Fin (d+1) → ℝ), let Y := fun μ u v => ∑ i, A μ u i * B μ v i; (∀ μ u v, -(2*(W/Δ))-1 ≤ Y μ u v ∧ Y μ u v ≤ 2*(W/Δ)-1) ∧ (∀ u v, sbBits u v = (fun _ => false) → ∃ μ, 1 ≤ Y μ u v) ∧ (∀ μ u v, sbBits u v ≠ (fun _ => false) → Y μ u v ≤ -1) := by
  classical
  obtain ⟨domain, hits⟩ := sb_block_domain hm
  let M (μ : SBCube p) (u : SBRow m) (v : SBCol m) : ℝ :=
    ∑ i, E.q μ (sbRowBits u) i * E.k μ (sbColBits v) i
  let h (μ : SBCube p) (u : SBRow m) := E.h μ (sbRowBits u)
  have noScore (μ : SBCube p) (u : SBRow m) (v : SBCol m)
      (hn : sbBits u v ≠ fun _ => false) : M μ u v ≤ h μ u - Δ :=
    E.h_no μ _ _ (fun hd => hn ((domain u v).mp hd))
  have spread (μ : SBCube p) (u : SBRow m) (v w : SBCol m) : M μ u v - M μ u w ≤ W :=
    E.h_spread μ _ _ _
  have ex (μ : SBCube p) (u : SBRow m) : ∃ w, ∀ v, M μ u v ≤ M μ u w := by
    obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image (M μ u) Finset.univ_nonempty
    exact ⟨w, fun v => hw v (Finset.mem_univ v)⟩
  choose w hw using ex
  let H (μ : SBCube p) (u : SBRow m) := M μ u (w μ u)
  let c (μ : SBCube p) (u : SBRow m) := min (h μ u) (H μ u + Δ)
  have hd := E.hΔ
  have hW := E.hW
  have bounds (μ : SBCube p) (u : SBRow m) (v : SBCol m) :
      c μ u - Δ - W ≤ M μ u v ∧ M μ u v ≤ c μ u + W - Δ := by
    have hs : H μ u - M μ u v ≤ W := spread μ u (w μ u) v
    have cap : c μ u ≤ H μ u + Δ := min_le_right _ _
    refine ⟨by linarith only [hs, cap], ?_⟩
    obtain ⟨n, hn⟩ := hits u
    have hn' := noScore μ u n hn
    have hs' := spread μ u v n
    have top : M μ u v ≤ H μ u := hw μ u v
    by_cases hc : h μ u ≤ H μ u + Δ
    · simp only [c, min_eq_left hc]
      linarith only [hn', hs']
    · simp only [c, min_eq_right (le_of_not_ge hc)]
      linarith only [top, hd, hW]
  let A (μ : SBCube p) (u : SBRow m) : Fin (d+1) → ℝ :=
    Fin.cons (1 - (2/Δ)*c μ u) (fun j => (2/Δ)*E.q μ (sbRowBits u) j)
  let B (μ : SBCube p) (v : SBCol m) : Fin (d+1) → ℝ :=
    Fin.cons 1 (E.k μ (sbColBits v))
  have dot (μ : SBCube p) (u : SBRow m) (v : SBCol m) :
      (∑ i, A μ u i * B μ v i) = 1 - (2/Δ)*c μ u + (2/Δ)*M μ u v := by
    simp only [M]
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp [A, B, mul_assoc]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro μ u v
    change -(2*(W/Δ))-1 ≤ ∑ i, A μ u i * B μ v i ∧ (∑ i, A μ u i * B μ v i) ≤ 2*(W/Δ)-1
    rw [dot]
    obtain ⟨hl, hu⟩ := bounds μ u v
    constructor <;> field_simp [hd] <;> linarith only [hl, hu]
  · intro u v hz
    obtain ⟨μ, hyes⟩ := E.h_yes _ _ ((domain u v).mpr hz)
    have hyes' : h μ u ≤ M μ u v := hyes
    have hcy : c μ u ≤ h μ u := min_le_left _ _
    refine ⟨μ, ?_⟩
    change 1 ≤ ∑ i, A μ u i * B μ v i
    rw [dot]
    field_simp [hd]
    linarith only [hyes', hcy]
  · intro μ u v hn
    have hn' := noScore μ u v hn
    have top : M μ u v ≤ H μ u := hw μ u v
    have hcn : M μ u v + Δ ≤ c μ u :=
      le_min (by linarith only [hn']) (by linarith only [top])
    change (∑ i, A μ u i * B μ v i) ≤ -1
    rw [dot]
    field_simp [hd]
    linarith only [hcn]
