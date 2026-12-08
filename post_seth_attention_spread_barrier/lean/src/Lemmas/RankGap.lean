import Lemmas.Correlation
import Lemmas.RankTrace
theorem sb_rank_gap {m k : ℕ} (hm : 1 ≤ m) (S : Matrix (SBRow m) (SBCol m) ℝ) (hr : ∀ u v, 0 ≤ S u v ∧ S u v ≤ (36:ℝ)^k/4) (hy : ∀ u v, sbBits u v = (fun _ => false) → 1 ≤ S u v) (hno : ∀ u v, sbBits u v ≠ (fun _ => false) → S u v ≤ 1/4) : (3:ℝ)^(sbDegree m) ≤ (S.rank:ℝ)*((36:ℝ)^k)^2 := by
  obtain ⟨ψ,hn,hp,hz⟩ := sb_cube_witness hm
  have hcorr := sb_correlation ψ S hn hp (fun u v => (hr u v).1) hy hno
  have htrace := sb_rank_trace S (sbLift ψ) (by positivity) (sb_lift_op ψ hn hz)
  have hc : (∑ u, ∑ v, (S u v)^2) ≤ (24:ℝ)^m*((36:ℝ)^k/4)^2 := by
    calc _ ≤ ∑ _u : SBRow m, ∑ _v : SBCol m, ((36:ℝ)^k/4)^2 := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (hr u v).1 (hr u v).2 2
         _ = _ := by simp [SBRow, SBCol, ← mul_assoc, ← mul_pow] <;> ring
  have hcl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hcorr 2) (by positivity : 0 ≤ (3:ℝ)^(sbDegree m)*24^m)
  have H := hcl.trans (htrace.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
  apply le_of_mul_le_mul_right (a:=(24:ℝ)^m) _ (by positivity)
  linarith only [H]
