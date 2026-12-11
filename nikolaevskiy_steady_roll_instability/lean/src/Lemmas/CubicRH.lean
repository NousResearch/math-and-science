import Lemmas.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace NikolaevskiyInstability.Proofs

open NikolaevskiyInstability

/-- Every monic real cubic `x^3 + c2 x^2 + c1 x + c0` has a real root (via 1D IVT). -/
private lemma real_cubic_exists_real_root (c2 c1 c0 : ℝ) :
    ∃ r : ℝ, r ^ 3 + c2 * r ^ 2 + c1 * r + c0 = 0 := by
  let p : ℝ → ℝ := fun x => x ^ 3 + c2 * x ^ 2 + c1 * x + c0
  have hp_cont : Continuous p := by fun_prop
  let M : ℝ := |c2| + |c1| + |c0| + 2
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
  have hMpos : 0 < M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hp_pos : 0 < p M := by
    dsimp [p]
    have h2 : -(|c2| * M ^ 2) ≤ c2 * M ^ 2 := by nlinarith [(abs_le.mp (le_refl |c2|)).1, sq_nonneg M]
    have h1 : -(|c1| * M ^ 2) ≤ c1 * M := by nlinarith [(abs_le.mp (le_refl |c1|)).1, abs_nonneg c1]
    have h0 : -(|c0| * M ^ 2) ≤ c0 := by
      have : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [(abs_le.mp (le_refl |c0|)).1, abs_nonneg c0]
    have hsum : (|c2| + |c1| + |c0|) * M ^ 2 < M ^ 3 := by dsimp [M]; nlinarith
    linarith
  have hp_neg : p (-M) < 0 := by
    dsimp [p]
    have h2 : c2 * (-M) ^ 2 ≤ |c2| * M ^ 2 := by nlinarith [(abs_le.mp (le_refl |c2|)).2, sq_nonneg M]
    have h1 : c1 * (-M) ≤ |c1| * M ^ 2 := by nlinarith [(abs_le.mp (le_refl |c1|)).1, abs_nonneg c1]
    have h0 : c0 ≤ |c0| * M ^ 2 := by
      have : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [(abs_le.mp (le_refl |c0|)).2, abs_nonneg c0]
    have hsum : (|c2| + |c1| + |c0|) * M ^ 2 < M ^ 3 := by dsimp [M]; nlinarith
    have hneg3 : (-M) ^ 3 = -(M ^ 3) := by ring
    linarith
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hp_cont.continuousOn ⟨hp_neg.le, hp_pos.le⟩
  exact ⟨r, hr⟩

/-- Helper: Type I (complex conjugate pair `u ± i v`, real root `r`) case of Theorem 3. -/
private lemma cubic_rh_typeI
    (c2 c1 c0 η r b c : ℝ)
    (hc2 : 0 < c2) (hrh : 0 < c0 - c2 * c1) (hη : 2 * η * ((c2 + 2 * η) ^ 2 + max c1 0) ≤ c0 - c2 * c1)
    (hc2_eq : c2 = b - r) (hc1_eq : c1 = c - r * b) (hc0_eq : c0 = -(r * c))
    (hΔ : b ^ 2 - 4 * c < 0) :
    ∃ z₀ : ℂ, ∃ ρ : ℝ,
      realCubic c2 c1 c0 z₀ = 0 ∧
      η ≤ z₀.re ∧ 0 < ρ ∧ ρ ≤ (2 : ℝ) / 3 * z₀.re ∧
      (∀ z : ℂ, ‖z - z₀‖ = ρ → z₀.re ^ 2 * max z₀.re (c2 / 3) / 18 ≤ ‖realCubic c2 c1 c0 z‖) ∧
      (0 ≤ c1 → ∀ z : ℂ, ‖z - z₀‖ = ρ →
        (8 : ℝ) / 9 * z₀.re * |z₀.im| * (c2 + 2 * z₀.re) ≤ ‖realCubic c2 c1 c0 z‖ ∧
        c1 + 2 * c2 * z₀.re + 3 * z₀.re ^ 2 ≤ z₀.im ^ 2) := by
  set u : ℝ := -b / 2 with hu_def
  set v : ℝ := Real.sqrt (-(b ^ 2 - 4 * c)) / 2 with hv_def
  have hb_eq : b = -(2 * u) := by linarith [hu_def]
  have hv_sq : v ^ 2 = c - u ^ 2 := by
    rw [hv_def, div_pow, Real.sq_sqrt (by linarith : 0 ≤ -(b ^ 2 - 4 * c)), hb_eq]; ring
  have hc_eq : c = u ^ 2 + v ^ 2 := by linarith [hv_sq]
  have hv_pos : 0 < v := by
    rw [hv_def]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have hr_eq : r = -(c2 + 2 * u) := by linarith [hc2_eq, hb_eq]
  have hv2_id : v ^ 2 = c1 + 2 * c2 * u + 3 * u ^ 2 := by
    rw [hc1_eq, hc_eq, hb_eq, hr_eq]; ring
  have hrh_id : c0 - c2 * c1 = 2 * u * ((c2 + u) ^ 2 + v ^ 2) := by
    rw [hc0_eq, hc2_eq, hc1_eq, hc_eq, hb_eq]; ring
  have hrh_id2 : c0 - c2 * c1 = 2 * u * ((c2 + 2 * u) ^ 2 + c1) := by
    rw [hrh_id, hv2_id]; ring
  have hu_pos : 0 < u := by
    have : 0 < (c2 + u) ^ 2 + v ^ 2 := by positivity
    nlinarith [hrh, hrh_id]
  have hη_le_u : η ≤ u := by
    by_contra hlt; push Not at hlt
    have hc1_le : c1 ≤ max c1 0 := le_max_left c1 0
    have hpos_br : 0 < (c2 + 2 * u) ^ 2 + c1 := by nlinarith [hv2_id, hv_pos]
    have h1 : (c2 + 2 * u) ^ 2 + c1 ≤ (c2 + 2 * η) ^ 2 + max c1 0 := by nlinarith
    have h2 : 2 * u * ((c2 + 2 * u) ^ 2 + c1) < 2 * η * ((c2 + 2 * η) ^ 2 + max c1 0) := by nlinarith
    linarith [hrh_id2, hη]
  let z₀ : ℂ := ⟨u, v⟩
  let z₁ : ℂ := ⟨u, -v⟩
  have hz0_re : z₀.re = u := rfl
  have hz0_im : z₀.im = v := rfl
  have hfac : ∀ z : ℂ, realCubic c2 c1 c0 z = (z - z₀) * (z - z₁) * (z - (r : ℂ)) := by
    intro z
    unfold realCubic
    have hq : (z - z₀) * (z - z₁) = z ^ 2 + (b : ℂ) * z + (c : ℂ) := by
      rw [hb_eq, hc_eq]
      apply Complex.ext
      · simp [z₀, z₁, sq]; ring
      · simp [z₀, z₁, sq]; ring
    rw [hq, hc2_eq, hc1_eq, hc0_eq]; push_cast; ring
  have hz0_root : realCubic c2 c1 c0 z₀ = 0 := by rw [hfac]; simp
  have hd : ‖z₀ - z₁‖ = 2 * v := by
    have : z₀ - z₁ = ⟨0, 2 * v⟩ := by apply Complex.ext <;> simp [z₀, z₁]; ring
    rw [this, Complex.norm_def, Complex.normSq_apply]
    simp only [zero_mul, zero_add]
    rw [← sq, Real.sqrt_sq (by linarith : 0 ≤ 2 * v)]
  have hr_lb : ∀ z : ℂ, (1 : ℝ) / 3 * u ≤ z.re → c2 + 2 * u ≤ ‖z - (r : ℂ)‖ := by
    intro z hzr
    have h1 : z.re - r ≤ ‖z - (r : ℂ)‖ := by
      simpa [Complex.sub_re] using (le_abs_self _).trans (Complex.abs_re_le_norm (z - (r : ℂ)))
    linarith [hr_eq]
  by_cases hvu : u ≤ v
  · refine ⟨z₀, (2 : ℝ) / 3 * u, hz0_root, hη_le_u, by positivity, le_refl _, ?_, ?_⟩
    · intro z hz
      have hzr : (1 : ℝ) / 3 * u ≤ z.re := by
        have h1 : |z.re - u| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re, hz0_re] using Complex.abs_re_le_norm (z - z₀)
        linarith [(abs_le.mp h1).1, hz]
      have hz_r := hr_lb z hzr
      have hz_z1 : (4 : ℝ) / 3 * v ≤ ‖z - z₁‖ := by
        have := norm_sub_norm_le (z₀ - z₁) (z₀ - z)
        have heq : (z₀ - z₁) - (z₀ - z) = z - z₁ := by ring
        rw [heq, norm_sub_rev z₀ z] at this
        linarith
      have hnorm : ‖realCubic c2 c1 c0 z‖ = ‖z - z₀‖ * ‖z - z₁‖ * ‖z - (r : ℂ)‖ := by
        rw [hfac, norm_mul, norm_mul]
      have hprod : (8 : ℝ) / 9 * u * v * (c2 + 2 * u) ≤ ‖realCubic c2 c1 c0 z‖ := by
        rw [hnorm, hz]
        have h1 : (2 : ℝ) / 3 * u * ((4 : ℝ) / 3 * v) ≤ (2 : ℝ) / 3 * u * ‖z - z₁‖ :=
          mul_le_mul_of_nonneg_left hz_z1 (by positivity)
        have h2 : (2 : ℝ) / 3 * u * ((4 : ℝ) / 3 * v) * (c2 + 2 * u) ≤
            (2 : ℝ) / 3 * u * ‖z - z₁‖ * ‖z - (r : ℂ)‖ :=
          mul_le_mul h1 hz_r (by positivity) (by positivity)
        have h3 : (2 : ℝ) / 3 * u * ((4 : ℝ) / 3 * v) * (c2 + 2 * u) = (8 : ℝ) / 9 * u * v * (c2 + 2 * u) := by ring
        linarith
      have hmax_le : max u (c2 / 3) ≤ c2 + 2 * u := max_le (by linarith) (by linarith)
      have hMpos : 0 ≤ max u (c2 / 3) := le_trans hu_pos.le (le_max_left _ _)
      have hu2_le : u ^ 2 ≤ u * v := by rw [sq]; exact mul_le_mul_of_nonneg_left hvu hu_pos.le
      have hmul_le : u ^ 2 * max u (c2 / 3) ≤ u * v * (c2 + 2 * u) :=
        mul_le_mul hu2_le hmax_le hMpos (by positivity)
      have hcomp : u ^ 2 * max u (c2 / 3) / 18 ≤ (8 : ℝ) / 9 * u * v * (c2 + 2 * u) := by
        have hnn : 0 ≤ u * v * (c2 + 2 * u) := by positivity
        linarith
      rw [hz0_re]; exact hcomp.trans hprod
    · intro _ z hz
      have hzr : (1 : ℝ) / 3 * u ≤ z.re := by
        have h1 : |z.re - u| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re, hz0_re] using Complex.abs_re_le_norm (z - z₀)
        linarith [(abs_le.mp h1).1, hz]
      have hz_r := hr_lb z hzr
      have hz_z1 : (4 : ℝ) / 3 * v ≤ ‖z - z₁‖ := by
        have := norm_sub_norm_le (z₀ - z₁) (z₀ - z)
        have heq : (z₀ - z₁) - (z₀ - z) = z - z₁ := by ring
        rw [heq, norm_sub_rev z₀ z] at this
        linarith
      have hnorm : ‖realCubic c2 c1 c0 z‖ = ‖z - z₀‖ * ‖z - z₁‖ * ‖z - (r : ℂ)‖ := by
        rw [hfac, norm_mul, norm_mul]
      rw [hz0_re, hz0_im, abs_of_pos hv_pos]
      refine ⟨?_, by linarith [hv2_id]⟩
      rw [hnorm, hz]
      have h1 : (2 : ℝ) / 3 * u * ((4 : ℝ) / 3 * v) ≤ (2 : ℝ) / 3 * u * ‖z - z₁‖ :=
        mul_le_mul_of_nonneg_left hz_z1 (by positivity)
      have h2 : (2 : ℝ) / 3 * u * ((4 : ℝ) / 3 * v) * (c2 + 2 * u) ≤
          (2 : ℝ) / 3 * u * ‖z - z₁‖ * ‖z - (r : ℂ)‖ :=
        mul_le_mul h1 hz_r (by positivity) (by positivity)
      have h3 : (2 : ℝ) / 3 * u * ((4 : ℝ) / 3 * v) * (c2 + 2 * u) = (8 : ℝ) / 9 * u * v * (c2 + 2 * u) := by ring
      linarith
  · push Not at hvu
    have hc1_neg : c1 < 0 := by nlinarith [hv2_id]
    have hmax_le : max u (c2 / 3) ≤ c2 + 2 * u := max_le (by linarith) (by linarith)
    have hMpos : 0 ≤ max u (c2 / 3) := le_trans hu_pos.le (le_max_left _ _)
    by_cases h2v : 2 * v ≤ (1 : ℝ) / 2 * u
    · refine ⟨z₀, (2 : ℝ) / 3 * u, hz0_root, hη_le_u, by positivity, le_refl _, ?_, fun hc1 => absurd hc1 (not_le.mpr hc1_neg)⟩
      intro z hz
      have hzr : (1 : ℝ) / 3 * u ≤ z.re := by
        have h1 : |z.re - u| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re, hz0_re] using Complex.abs_re_le_norm (z - z₀)
        linarith [(abs_le.mp h1).1, hz]
      have hz_r := hmax_le.trans (hr_lb z hzr)
      have hz_z1 : (1 : ℝ) / 6 * u ≤ ‖z - z₁‖ := by
        have := norm_sub_norm_le (z - z₀) (z₁ - z₀)
        have heq : (z - z₀) - (z₁ - z₀) = z - z₁ := by ring
        rw [heq, norm_sub_rev z₁ z₀] at this
        linarith
      have hnorm : ‖realCubic c2 c1 c0 z‖ = ‖z - z₀‖ * ‖z - z₁‖ * ‖z - (r : ℂ)‖ := by
        rw [hfac, norm_mul, norm_mul]
      rw [hz0_re, hnorm, hz]
      have h1 : (2 : ℝ) / 3 * u * ((1 : ℝ) / 6 * u) ≤ (2 : ℝ) / 3 * u * ‖z - z₁‖ :=
        mul_le_mul_of_nonneg_left hz_z1 (by positivity)
      have h2 : (2 : ℝ) / 3 * u * ((1 : ℝ) / 6 * u) * max u (c2 / 3) ≤
          (2 : ℝ) / 3 * u * ‖z - z₁‖ * ‖z - (r : ℂ)‖ :=
        mul_le_mul h1 hz_r hMpos (by positivity)
      have h3 : (2 : ℝ) / 3 * u * ((1 : ℝ) / 6 * u) * max u (c2 / 3) = 2 * (u ^ 2 * max u (c2 / 3) / 18) := by ring
      have h4 : 0 ≤ u ^ 2 * max u (c2 / 3) / 18 := by positivity
      linarith
    · push Not at h2v
      refine ⟨z₀, (1 : ℝ) / 3 * u, hz0_root, hη_le_u, by positivity, by rw [hz0_re]; linarith, ?_, fun hc1 => absurd hc1 (not_le.mpr hc1_neg)⟩
      intro z hz
      have hzr : (1 : ℝ) / 3 * u ≤ z.re := by
        have h1 : |z.re - u| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re, hz0_re] using Complex.abs_re_le_norm (z - z₀)
        linarith [(abs_le.mp h1).1, hz]
      have hz_r := hmax_le.trans (hr_lb z hzr)
      have hz_z1 : (1 : ℝ) / 6 * u ≤ ‖z - z₁‖ := by
        have := norm_sub_norm_le (z₀ - z₁) (z₀ - z)
        have heq : (z₀ - z₁) - (z₀ - z) = z - z₁ := by ring
        rw [heq, norm_sub_rev z₀ z] at this
        linarith
      have hnorm : ‖realCubic c2 c1 c0 z‖ = ‖z - z₀‖ * ‖z - z₁‖ * ‖z - (r : ℂ)‖ := by
        rw [hfac, norm_mul, norm_mul]
      rw [hz0_re, hnorm, hz]
      have h1 : (1 : ℝ) / 3 * u * ((1 : ℝ) / 6 * u) ≤ (1 : ℝ) / 3 * u * ‖z - z₁‖ :=
        mul_le_mul_of_nonneg_left hz_z1 (by positivity)
      have h2 : (1 : ℝ) / 3 * u * ((1 : ℝ) / 6 * u) * max u (c2 / 3) ≤
          (1 : ℝ) / 3 * u * ‖z - z₁‖ * ‖z - (r : ℂ)‖ :=
        mul_le_mul h1 hz_r hMpos (by positivity)
      have h3 : (1 : ℝ) / 3 * u * ((1 : ℝ) / 6 * u) * max u (c2 / 3) = u ^ 2 * max u (c2 / 3) / 18 := by ring
      linarith

/-- Helper: Type II (three real roots `r0 ≥ r1 ≥ r2`) case of Theorem 3. -/
private lemma cubic_rh_typeII
    (c2 c1 c0 η r0 r1 r2 : ℝ)
    (hc2 : 0 < c2) (hrh : 0 < c0 - c2 * c1) (hη : 2 * η * ((c2 + 2 * η) ^ 2 + max c1 0) ≤ c0 - c2 * c1)
    (hr21 : r2 ≤ r1) (hr10 : r1 ≤ r0)
    (hsum : r0 + r1 + r2 = -c2)
    (hpair : r0 * r1 + r1 * r2 + r2 * r0 = c1)
    (hprod : r0 * r1 * r2 = -c0)
    (hfac : ∀ z : ℂ, realCubic c2 c1 c0 z = (z - (r0 : ℂ)) * (z - (r1 : ℂ)) * (z - (r2 : ℂ))) :
    ∃ z₀ : ℂ, ∃ ρ : ℝ,
      realCubic c2 c1 c0 z₀ = 0 ∧
      η ≤ z₀.re ∧ 0 < ρ ∧ ρ ≤ (2 : ℝ) / 3 * z₀.re ∧
      (∀ z : ℂ, ‖z - z₀‖ = ρ → z₀.re ^ 2 * max z₀.re (c2 / 3) / 18 ≤ ‖realCubic c2 c1 c0 z‖) ∧
      (0 ≤ c1 → ∀ z : ℂ, ‖z - z₀‖ = ρ →
        (8 : ℝ) / 9 * z₀.re * |z₀.im| * (c2 + 2 * z₀.re) ≤ ‖realCubic c2 c1 c0 z‖ ∧
        c1 + 2 * c2 * z₀.re + 3 * z₀.re ^ 2 ≤ z₀.im ^ 2) := by
  have hrh_prod : c0 - c2 * c1 = (r0 + r1) * (-(r1 + r2)) * (-(r2 + r0)) := by
    have hc0 : c0 = -(r0 * r1 * r2) := by linarith
    have hc2' : c2 = -(r0 + r1 + r2) := by linarith
    rw [hc0, hc2', ← hpair]; ring
  have hr0_pos : 0 < r0 := by
    by_contra hle; push Not at hle
    have h1 : r0 + r1 ≤ 0 := by linarith
    have h2 : 0 ≤ -(r1 + r2) := by linarith
    have h3 : 0 ≤ -(r2 + r0) := by linarith
    have hnp : (r0 + r1) * (-(r1 + r2)) * (-(r2 + r0)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3
    linarith
  have hr12_neg : 0 < -(r1 + r2) := by linarith
  have hr01_pos : 0 < r0 + r1 ∧ 0 < -(r2 + r0) := by
    have hpp : 0 < (r0 + r1) * (-(r2 + r0)) := by nlinarith [hrh, hrh_prod, hr12_neg]
    rcases lt_or_ge (r0 + r1) 0 with h | h
    · exfalso
      have hpos2 : 0 < -(r2 + r0) := by linarith
      have : (r0 + r1) * (-(r2 + r0)) < 0 := mul_neg_of_neg_of_pos h hpos2
      linarith
    · have hpos1 : 0 < r0 + r1 := lt_of_le_of_ne h (by intro heq; rw [← heq] at hpp; norm_num at hpp)
      exact ⟨hpos1, by nlinarith⟩
  have hr2_le1 : r2 ≤ -r0 := by linarith [hr01_pos.2]
  have hr2_le2 : r2 ≤ -(c2 / 3) := by linarith
  have hc1_neg : c1 < 0 := by
    have hr2_eq : r2 = -(c2 + r0 + r1) := by linarith
    have : c1 = r0 * r1 - (r0 + r1) * (c2 + r0 + r1) := by rw [← hpair, hr2_eq]; ring
    nlinarith [hr01_pos.1, sq_nonneg (r0 - r1)]
  have hrh_ub : c0 - c2 * c1 ≤ 2 * r0 * (c2 + r0) ^ 2 := by
    rw [hrh_prod]
    have h1 : r0 + r1 ≤ 2 * r0 := by linarith
    have h2 : -(r1 + r2) = c2 + r0 := by linarith
    have h3 : -(r2 + r0) = c2 + r1 := by linarith
    have h4 : c2 + r1 ≤ c2 + r0 := by linarith
    rw [h2, h3]
    have ha : (r0 + r1) * (c2 + r0) ≤ 2 * r0 * (c2 + r0) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have hb : (r0 + r1) * (c2 + r0) * (c2 + r1) ≤ 2 * r0 * (c2 + r0) * (c2 + r0) :=
      mul_le_mul ha h4 (by linarith [hr01_pos.2]) (by positivity)
    linarith [show 2 * r0 * (c2 + r0) * (c2 + r0) = 2 * r0 * (c2 + r0) ^ 2 by ring]
  have hη_le_r0 : η ≤ r0 := by
    by_contra hlt; push Not at hlt
    have hmax0 : 0 ≤ max c1 0 := le_max_right c1 0
    have hsq_le : (c2 + r0) ^ 2 ≤ (c2 + 2 * η) ^ 2 + max c1 0 := by
      have : (c2 + r0) ^ 2 ≤ (c2 + 2 * η) ^ 2 := by nlinarith
      linarith
    have h1 : 2 * r0 * (c2 + r0) ^ 2 < 2 * η * (c2 + r0) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h2 : 2 * η * (c2 + r0) ^ 2 ≤ 2 * η * ((c2 + 2 * η) ^ 2 + max c1 0) :=
      mul_le_mul_of_nonneg_left hsq_le (by linarith)
    linarith [hrh_ub, hη]
  let z₀ : ℂ := (r0 : ℂ)
  have hz0_re : z₀.re = r0 := Complex.ofReal_re r0
  have hz0_root : realCubic c2 c1 c0 z₀ = 0 := by rw [hfac]; simp [z₀]
  have hd : ‖z₀ - (r1 : ℂ)‖ = r0 - r1 := by
    have : z₀ - (r1 : ℂ) = ((r0 - r1 : ℝ) : ℂ) := by dsimp [z₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hMpos : 0 ≤ max r0 (c2 / 3) := le_trans hr0_pos.le (le_max_left _ _)
  have hr2_lb : ∀ z : ℂ, (1 : ℝ) / 3 * r0 ≤ z.re → max r0 (c2 / 3) ≤ ‖z - (r2 : ℂ)‖ := by
    intro z hzr
    have h1 : z.re - r2 ≤ ‖z - (r2 : ℂ)‖ := by
      simpa [Complex.sub_re] using (le_abs_self _).trans (Complex.abs_re_le_norm (z - (r2 : ℂ)))
    have h2 : max r0 (c2 / 3) ≤ -r2 := max_le (by linarith) (by linarith)
    linarith
  by_cases hd01 : r0 - r1 ≤ (1 : ℝ) / 2 * r0
  · refine ⟨z₀, (2 : ℝ) / 3 * r0, hz0_root, by rw [hz0_re]; exact hη_le_r0, by positivity, by rw [hz0_re], ?_, fun hc1 => absurd hc1 (not_le.mpr hc1_neg)⟩
    intro z hz
    have hzr : (1 : ℝ) / 3 * r0 ≤ z.re := by
      have h1 : |z.re - r0| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re, hz0_re] using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_le.mp h1).1, hz]
    have hz_r2 := hr2_lb z hzr
    have hz_r1 : (1 : ℝ) / 6 * r0 ≤ ‖z - (r1 : ℂ)‖ := by
      have := norm_sub_norm_le (z - z₀) ((r1 : ℂ) - z₀)
      have heq : (z - z₀) - ((r1 : ℂ) - z₀) = z - (r1 : ℂ) := by ring
      rw [heq, norm_sub_rev (r1 : ℂ) z₀] at this
      linarith
    have hnorm : ‖realCubic c2 c1 c0 z‖ = ‖z - z₀‖ * ‖z - (r1 : ℂ)‖ * ‖z - (r2 : ℂ)‖ := by
      rw [hfac, norm_mul, norm_mul]
    rw [hz0_re, hnorm, hz]
    have h1 : (2 : ℝ) / 3 * r0 * ((1 : ℝ) / 6 * r0) ≤ (2 : ℝ) / 3 * r0 * ‖z - (r1 : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hz_r1 (by positivity)
    have h2 : (2 : ℝ) / 3 * r0 * ((1 : ℝ) / 6 * r0) * max r0 (c2 / 3) ≤
        (2 : ℝ) / 3 * r0 * ‖z - (r1 : ℂ)‖ * ‖z - (r2 : ℂ)‖ :=
      mul_le_mul h1 hz_r2 hMpos (by positivity)
    have h3 : (2 : ℝ) / 3 * r0 * ((1 : ℝ) / 6 * r0) * max r0 (c2 / 3) = 2 * (r0 ^ 2 * max r0 (c2 / 3) / 18) := by ring
    have h4 : 0 ≤ r0 ^ 2 * max r0 (c2 / 3) / 18 := by positivity
    linarith
  · push Not at hd01
    refine ⟨z₀, (1 : ℝ) / 3 * r0, hz0_root, by rw [hz0_re]; exact hη_le_r0, by positivity, by rw [hz0_re]; linarith, ?_, fun hc1 => absurd hc1 (not_le.mpr hc1_neg)⟩
    intro z hz
    have hzr : (1 : ℝ) / 3 * r0 ≤ z.re := by
      have h1 : |z.re - r0| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re, hz0_re] using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_le.mp h1).1, hz]
    have hz_r2 := hr2_lb z hzr
    have hz_r1 : (1 : ℝ) / 6 * r0 ≤ ‖z - (r1 : ℂ)‖ := by
      have := norm_sub_norm_le (z₀ - (r1 : ℂ)) (z₀ - z)
      have heq : (z₀ - (r1 : ℂ)) - (z₀ - z) = z - (r1 : ℂ) := by ring
      rw [heq, norm_sub_rev z₀ z] at this
      linarith
    have hnorm : ‖realCubic c2 c1 c0 z‖ = ‖z - z₀‖ * ‖z - (r1 : ℂ)‖ * ‖z - (r2 : ℂ)‖ := by
      rw [hfac, norm_mul, norm_mul]
    rw [hz0_re, hnorm, hz]
    have h1 : (1 : ℝ) / 3 * r0 * ((1 : ℝ) / 6 * r0) ≤ (1 : ℝ) / 3 * r0 * ‖z - (r1 : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hz_r1 (by positivity)
    have h2 : (1 : ℝ) / 3 * r0 * ((1 : ℝ) / 6 * r0) * max r0 (c2 / 3) ≤
        (1 : ℝ) / 3 * r0 * ‖z - (r1 : ℂ)‖ * ‖z - (r2 : ℂ)‖ :=
      mul_le_mul h1 hz_r2 hMpos (by positivity)
    have h3 : (1 : ℝ) / 3 * r0 * ((1 : ℝ) / 6 * r0) * max r0 (c2 / 3) = r0 ^ 2 * max r0 (c2 / 3) / 18 := by ring
    linarith

/-- Proof of Theorem 3: Quantitative Cubic Routh–Hurwitz Lower Bound. -/
lemma cubic_routh_hurwitz_quantitative_proof
    (c2 c1 c0 η : ℝ)
    (hc2 : 0 < c2)
    (hrh : 0 < c0 - c2 * c1)
    (_hη_pos : 0 < η)
    (hη : 2 * η * ((c2 + 2 * η) ^ 2 + max c1 0) ≤ c0 - c2 * c1) :
    ∃ z₀ : ℂ, ∃ ρ : ℝ,
      realCubic c2 c1 c0 z₀ = 0 ∧
      η ≤ z₀.re ∧
      0 < ρ ∧
      ρ ≤ (2 : ℝ) / 3 * z₀.re ∧
      (∀ z : ℂ, ‖z - z₀‖ = ρ →
        z₀.re ^ 2 * max z₀.re (c2 / 3) / 18 ≤ ‖realCubic c2 c1 c0 z‖) ∧
      (0 ≤ c1 →
        ∀ z : ℂ, ‖z - z₀‖ = ρ →
          (8 : ℝ) / 9 * z₀.re * |z₀.im| * (c2 + 2 * z₀.re) ≤ ‖realCubic c2 c1 c0 z‖ ∧
          c1 + 2 * c2 * z₀.re + 3 * z₀.re ^ 2 ≤ z₀.im ^ 2) := by
  obtain ⟨r, hr⟩ := real_cubic_exists_real_root c2 c1 c0
  let b : ℝ := c2 + r
  let c : ℝ := c1 + r * b
  have hc2_eq : c2 = b - r := by dsimp [b]; ring
  have hc1_eq : c1 = c - r * b := by dsimp [c]; ring
  have hc0_eq : c0 = -(r * c) := by dsimp [b, c]; linarith [hr]
  by_cases hΔ : b ^ 2 - 4 * c < 0
  · exact cubic_rh_typeI c2 c1 c0 η r b c hc2 hrh hη hc2_eq hc1_eq hc0_eq hΔ
  · push Not at hΔ
    let s1 : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    let s2 : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    have hb_sum : b = -(s1 + s2) := by dsimp [s1, s2]; ring
    have hs_prod : s1 * s2 = c := by
      dsimp [s1, s2]
      have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hΔ
      nlinarith
    have hs21 : s2 ≤ s1 := by dsimp [s1, s2]; linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)]
    have hfac_rs : ∀ z : ℂ, realCubic c2 c1 c0 z = (z - (r : ℂ)) * (z - (s1 : ℂ)) * (z - (s2 : ℂ)) := by
      intro z; unfold realCubic; rw [hc2_eq, hc1_eq, hc0_eq, hb_sum, ← hs_prod]; push_cast; ring
    have hsum_rs : r + s1 + s2 = -c2 := by rw [hc2_eq, hb_sum]; ring
    have hpair_rs : r * s1 + s1 * s2 + s2 * r = c1 := by rw [hc1_eq, hb_sum, ← hs_prod]; ring
    have hprod_rs : r * s1 * s2 = -c0 := by rw [hc0_eq, ← hs_prod]; ring
    rcases le_total r s2 with hrs2 | hs2r
    · exact cubic_rh_typeII c2 c1 c0 η s1 s2 r hc2 hrh hη hrs2 hs21
        (by linarith) (by linarith) (by linarith) (fun z => by rw [hfac_rs z]; ring)
    · rcases le_total r s1 with hrs1 | hs1r
      · exact cubic_rh_typeII c2 c1 c0 η s1 r s2 hc2 hrh hη hs2r hrs1
          (by linarith) (by linarith) (by linarith) (fun z => by rw [hfac_rs z]; ring)
      · exact cubic_rh_typeII c2 c1 c0 η r s1 s2 hc2 hrh hη hs21 hs1r
          hsum_rs hpair_rs hprod_rs hfac_rs

end NikolaevskiyInstability.Proofs
