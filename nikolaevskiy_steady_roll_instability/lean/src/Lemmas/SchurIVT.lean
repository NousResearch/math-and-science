import Lemmas.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

namespace NikolaevskiyInstability.Proofs

open NikolaevskiyInstability

/-- Proof of Theorem 1: Exact Infinite-Dimensional `3 × 3` Schur-Complement Reduction. -/
lemma schur_complement_eigenvector_proof
    {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]
    (Lcc : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Tail →ₗ[ℂ] (Fin 3 → ℂ))
    (C : (Fin 3 → ℂ) →ₗ[ℂ] Tail)
    (Ltt : Tail →ₗ[ℂ] Tail)
    (Λ : ℂ)
    (R : Tail →ₗ[ℂ] Tail)
    (hR : ∀ w : Tail, Ltt (R w) - Λ • R w = w)
    (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ v : Fin 3 → ℂ, S.mulVec v = Lcc.mulVec v - B (R (C v)))
    (hdet : (Λ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - S).det = 0) :
    ∃ (vc : Fin 3 → ℂ) (vt : Tail),
      vc ≠ 0 ∧
      Lcc.mulVec vc + B vt = Λ • vc ∧
      C vc + Ltt vt = Λ • vt := by
  obtain ⟨vc, hvc_ne, hvc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨vc, -R (C vc), hvc_ne, ?_, ?_⟩
  · have h1 : Λ • vc - S.mulVec vc = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hvc_ker
    have h2 : S.mulVec vc = Λ • vc := sub_eq_zero.mp h1 |>.symm
    rw [hS vc] at h2
    simpa [map_neg, sub_eq_add_neg] using h2
  · have hrc := hR (C vc)
    rw [map_neg, smul_neg]
    calc C vc + -Ltt (R (C vc))
        = (Ltt (R (C vc)) - Λ • R (C vc)) + -Ltt (R (C vc)) := by rw [hrc]
      _ = -(Λ • R (C vc)) := by abel

/-- Proof of Theorem 2: 1D Real IVT Instability Criterion for `3 × 3` Schur Complements. -/
lemma real_ivt_instability_proof
    (S : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x₀ : ℝ) (hx₀ : 0 ≤ x₀)
    (hcont : ∀ i j : Fin 3, ContinuousOn (fun t => S t i j) (Set.Ici x₀))
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ x₀, ∀ i j : Fin 3, |S t i j| ≤ M)
    (hneg : (x₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S x₀).det < 0) :
    ∃ Λ : ℝ, x₀ < Λ ∧ (Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S Λ).det = 0 := by
  obtain ⟨M, hM0, hM⟩ := hbdd
  let f : ℝ → ℝ := fun t => (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S t).det
  have hf_cont : ContinuousOn f (Set.Ici x₀) := by
    have h_eq : f = fun t =>
        (t - S t 0 0) * ((t - S t 1 1) * (t - S t 2 2) - (-S t 1 2) * (-S t 2 1)) -
        (-S t 0 1) * ((-S t 1 0) * (t - S t 2 2) - (-S t 1 2) * (-S t 2 0)) +
        (-S t 0 2) * ((-S t 1 0) * (-S t 2 1) - (t - S t 1 1) * (-S t 2 0)) := by
      funext t
      simp [f, Matrix.det_fin_three]
      ring
    rw [h_eq]
    have cid : ContinuousOn (fun t : ℝ => t) (Set.Ici x₀) := continuousOn_id
    fun_prop (disch := assumption)
  let T : ℝ := x₀ + 6 * M + 2
  have hT_gt : x₀ < T := by dsimp [T]; linarith
  have hT_ge : x₀ ≤ T := hT_gt.le
  have hfT_pos : 0 < f T := by
    have hb : ∀ i j : Fin 3, |S T i j| ≤ M := hM T hT_ge
    have hdiag : ∀ i : Fin 3, 5 * M + 2 ≤ T - S T i i := by
      intro i
      have hi := (abs_le.mp (hb i i)).2
      dsimp [T]; linarith
    have h00 := hdiag 0
    have h11 := hdiag 1
    have h22 := hdiag 2
    have hdet_exp : f T =
        (T - S T 0 0) * (T - S T 1 1) * (T - S T 2 2)
        - (T - S T 0 0) * (S T 1 2 * S T 2 1)
        - (T - S T 1 1) * (S T 0 2 * S T 2 0)
        - (T - S T 2 2) * (S T 0 1 * S T 1 0)
        - S T 0 1 * S T 1 2 * S T 2 0
        - S T 0 2 * S T 1 0 * S T 2 1 := by
      simp [f, Matrix.det_fin_three]; ring
    have hprod2 : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → a * b ≤ M ^ 2 := by
      intro a b ha hb
      calc a * b ≤ |a * b| := le_abs_self _
        _ = |a| * |b| := abs_mul a b
        _ ≤ M * M := mul_le_mul ha hb (abs_nonneg b) hM0
        _ = M ^ 2 := by ring
    have hprod3 : ∀ a b c : ℝ, |a| ≤ M → |b| ≤ M → |c| ≤ M → a * b * c ≤ M ^ 3 := by
      intro a b c ha hb hc
      calc a * b * c ≤ |a * b * c| := le_abs_self _
        _ = |a| * |b| * |c| := by rw [abs_mul, abs_mul]
        _ ≤ M * M * M := mul_le_mul (mul_le_mul ha hb (abs_nonneg b) hM0) hc (abs_nonneg c) (by positivity)
        _ = M ^ 3 := by ring
    have h12_21 := hprod2 (S T 1 2) (S T 2 1) (hb 1 2) (hb 2 1)
    have h02_20 := hprod2 (S T 0 2) (S T 2 0) (hb 0 2) (hb 2 0)
    have h01_10 := hprod2 (S T 0 1) (S T 1 0) (hb 0 1) (hb 1 0)
    have h012 := hprod3 (S T 0 1) (S T 1 2) (S T 2 0) (hb 0 1) (hb 1 2) (hb 2 0)
    have h021 := hprod3 (S T 0 2) (S T 1 0) (S T 2 1) (hb 0 2) (hb 1 0) (hb 2 1)
    have hA : 0 < T - S T 0 0 := by linarith
    have hB : 0 < T - S T 1 1 := by linarith
    have hC : 0 < T - S T 2 2 := by linarith
    have hBC : 3 * M ^ 2 + 2 * M ^ 2 + 4 ≤ (T - S T 1 1) * (T - S T 2 2) := by nlinarith
    have hAC : 3 * M ^ 2 + 2 * M ^ 2 + 4 ≤ (T - S T 0 0) * (T - S T 2 2) := by nlinarith
    have hAB : 3 * M ^ 2 + 2 * M ^ 2 + 4 ≤ (T - S T 0 0) * (T - S T 1 1) := by nlinarith
    rw [hdet_exp]
    nlinarith
  have hsub : Set.Icc x₀ T ⊆ Set.Ici x₀ := fun x hx => hx.1
  have hmem : (0 : ℝ) ∈ Set.Icc (f x₀) (f T) := ⟨hneg.le, hfT_pos.le⟩
  obtain ⟨Λ, hΛ_mem, hΛ_zero⟩ := intermediate_value_Icc hT_ge (hf_cont.mono hsub) hmem
  have hΛ_gt : x₀ < Λ := by
    rcases eq_or_lt_of_le hΛ_mem.1 with rfl | hlt
    · exfalso; linarith [hneg, hΛ_zero]
    · exact hlt
  exact ⟨Λ, hΛ_gt, hΛ_zero⟩

/-- Proof of Theorem 4: Minimum Modulus Principle Complex Instability Criterion. -/
lemma minimum_modulus_zero_existence_proof
    (h p₀ : ℂ → ℂ) (z₀ : ℂ) (ρ L : ℝ)
    (hρ : 0 < ρ)
    (hre : ρ < z₀.re)
    (hL : 0 < L)
    (hdiff : DifferentiableOn ℂ h (Metric.ball z₀ ρ))
    (hcont : ContinuousOn h (Metric.closedBall z₀ ρ))
    (hp0_zero : p₀ z₀ = 0)
    (hp0_bdry : ∀ z : ℂ, ‖z - z₀‖ = ρ → L ≤ ‖p₀ z‖)
    (hpert : ∀ z : ℂ, ‖z - z₀‖ ≤ ρ → 2 * ‖h z - p₀ z‖ < L) :
    ∃ Λ : ℂ, ‖Λ - z₀‖ ≤ ρ ∧ 0 < Λ.re ∧ h Λ = 0 := by
  by_contra hno
  push Not at hno
  have hne : ∀ z ∈ Metric.closedBall z₀ ρ, h z ≠ 0 := by
    intro z hz
    have hdist : ‖z - z₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz_re : 0 < z.re := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_le.mp h1).1]
    exact hno z hdist hz_re
  let g : ℂ → ℂ := fun z => (h z)⁻¹
  have hg_diff : DiffContOnCl ℂ g (Metric.ball z₀ ρ) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hdiff z hz).inv (hne z (Metric.ball_subset_closedBall hz))
    · have hcl := Metric.closure_ball_subset_closedBall (x := z₀) (ε := ρ)
      exact (hcont.mono hcl).inv₀ (fun z hz => hne z (hcl hz))
  have hbdry : ∀ z ∈ frontier (Metric.ball z₀ ρ), ‖g z‖ ≤ (L / 2)⁻¹ := by
    intro z hz
    have hnorm_eq : ‖z - z₀‖ = ρ := by
      have hfr := Metric.frontier_ball_subset_sphere (x := z₀) (ε := ρ) hz
      simpa [Metric.mem_sphere, dist_eq_norm] using hfr
    have hp := hp0_bdry z hnorm_eq
    have hpe := hpert z hnorm_eq.le
    have hhz_lb : L / 2 < ‖h z‖ := by
      have htri : ‖p₀ z‖ - ‖h z - p₀ z‖ ≤ ‖h z‖ := by
        have := norm_sub_norm_le (p₀ z) (h z)
        rw [norm_sub_rev] at this
        linarith
      linarith
    have hL2 : 0 < L / 2 := by linarith
    dsimp [g]
    rw [norm_inv]
    exact inv_anti₀ hL2 hhz_lb.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball) hg_diff hbdry (subset_closure (Metric.mem_ball_self hρ))
  have hz0_pert : ‖h z₀‖ < L / 2 := by
    have := hpert z₀ (by simp [hρ.le])
    rw [hp0_zero, sub_zero] at this
    linarith
  have hz0_pos : 0 < ‖h z₀‖ := norm_pos_iff.mpr (hne z₀ (Metric.mem_closedBall_self hρ.le))
  have hgt : (L / 2)⁻¹ < ‖g z₀‖ := by
    dsimp [g]
    rw [norm_inv]
    exact inv_strictAnti₀ hz0_pos hz0_pert
  linarith

end NikolaevskiyInstability.Proofs
