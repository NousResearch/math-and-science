import Lemmas.LambertCoordinate

open UpperHalfPlane ModularForm EisensteinSeries Derivative
namespace V7

private lemma sum_eis_to_lambert (k : ℕ) (τ : ℍ) : (∑' (n : ℕ+), ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = ∑' n : ℕ, (sig k (n+1) : ℂ) * qVar τ ^ (n+1) := by
  simp only [zpow_natCast, ArithmeticFunction.sigma_apply]
  exact tsum_pnat_eq_tsum_succ (f := fun m => (sig k m : ℂ) * qVar τ ^ m)

lemma aa_eq_neg_E₄_div (τ : ℍ) : aa τ = -(E₄ τ) / 48 := by
  have h := q_expansion_bernoulli (k := 4) (by decide) (by decide) τ
  rw [sum_eis_to_lambert 3 τ] at h
  have hB : bernoulli 4 = -1 / 30 := by decide +kernel
  change aa τ = -((E (k := 4) (by decide)) τ) / 48
  rw [h, hB]
  norm_num [aa]

lemma bb_eq_E₆_div (τ : ℍ) : bb τ = E₆ τ / 864 := by
  have h := q_expansion_bernoulli (k := 6) (by decide) (by decide) τ
  rw [sum_eis_to_lambert 5 τ] at h
  have hB : bernoulli 6 = 1 / 42 := by decide +kernel
  change bb τ = ((E (k := 6) (by decide)) τ) / 864
  rw [h, hB]
  norm_num [bb]

lemma disc_eq_modularDiscriminant (τ : ℍ) : disc (aa τ) (bb τ) = ModularForm.discriminant τ := by
  rw [aa_eq_neg_E₄_div, bb_eq_E₆_div, discriminant_eq_E₄_cube_sub_E₆_sq]
  unfold disc
  ring

private lemma eis_den_ne_zero (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := by
  intro h
  exact discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

lemma jp_eq_eis_ratio (τ : ℍ) : jp τ = (1728 * E₄ τ ^ 3) / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  unfold jp jInv
  rw [disc_eq_modularDiscriminant, discriminant_eq_E₄_cube_sub_E₆_sq, aa_eq_neg_E₄_div]
  rw [div_div_eq_mul_div]
  ring

private lemma scaled_nonzero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private lemma hasDerivAt_four (τ : ℍ) : HasDerivAt (⇑E₄ ∘ ofComplex) ((2 * (Real.pi : ℂ) * Complex.I) * ((E2 τ * E₄ τ - E₆ τ) / 3)) (τ : ℂ) := by
  apply (UpperHalfPlane.mdifferentiableAt_iff.mp (E₄.holo' τ)).hasDerivAt.congr_deriv
  have h := congrFun normalizedDerivOfComplex_E₄ τ
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv (⇑E₄ ∘ ofComplex) (τ : ℂ) = (3 : ℂ)⁻¹ * (E2 τ * E₄ τ - E₆ τ) at h
  rw [← div_eq_inv_mul, div_eq_iff scaled_nonzero] at h
  exact h.trans (by ring)

private lemma hasDerivAt_six (τ : ℍ) : HasDerivAt (⇑E₆ ∘ ofComplex) ((2 * (Real.pi : ℂ) * Complex.I) * ((E2 τ * E₆ τ - E₄ τ ^ 2) / 2)) (τ : ℂ) := by
  apply (UpperHalfPlane.mdifferentiableAt_iff.mp (E₆.holo' τ)).hasDerivAt.congr_deriv
  have h := congrFun normalizedDerivOfComplex_E₆ τ
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv (⇑E₆ ∘ ofComplex) (τ : ℂ) = (2 : ℂ)⁻¹ * (E2 τ * E₆ τ - E₄ τ ^ 2) at h
  rw [← div_eq_inv_mul, div_eq_iff scaled_nonzero] at h
  exact h.trans (by ring)

private lemma hasDerivAt_quot_ramanujan {f g : ℂ → ℂ} {z u t : ℂ}
    (hf : HasDerivAt f (t * ((u * f z - g z) / 3)) z)
    (hg : HasDerivAt g (t * ((u * g z - f z ^ 2) / 2)) z)
    (hd : f z ^ 3 - g z ^ 2 ≠ 0) :
    HasDerivAt (fun v => (1728 * f v ^ 3) / (f v ^ 3 - g v ^ 2))
      (-(1728 * t * f z ^ 2 * g z) / (f z ^ 3 - g z ^ 2)) z := by
  have hx := (hf.pow 3).const_mul (1728 : ℂ)
  have hy := (hf.pow 3).sub (hg.pow 2)
  apply (hx.div hy hd).congr_deriv
  simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]
  field_simp [hd]
  ring

lemma jp_hasDerivAt_eis (τ : ℍ) : HasDerivAt jp (-(1728 * (2 * (Real.pi : ℂ) * Complex.I) * E₄ τ ^ 2 * E₆ τ) / (E₄ τ ^ 3 - E₆ τ ^ 2)) (τ : ℂ) := by
  let f : ℂ → ℂ := ⇑E₄ ∘ ofComplex
  let g : ℂ → ℂ := ⇑E₆ ∘ ofComplex
  have hf : f τ = E₄ τ := comp_ofComplex _ _
  have hg : g τ = E₆ τ := comp_ofComplex _ _
  have h := hasDerivAt_quot_ramanujan (f := f) (g := g) (z := (τ : ℂ)) (u := E2 τ) (t := 2 * (Real.pi : ℂ) * Complex.I)
    (by rw [hf, hg]; exact hasDerivAt_four τ)
    (by rw [hf, hg]; exact hasDerivAt_six τ)
    (by rw [hf, hg]; exact eis_den_ne_zero τ)
  rw [hf, hg] at h
  apply h.congr_of_eventuallyEq
  have hn : upperHalfPlaneSet ∈ nhds (τ : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  filter_upwards [hn] with v hv
  let w : ℍ := ⟨v, hv⟩
  change jp (w : ℂ) = (1728 * (⇑E₄ ∘ ofComplex) w ^ 3) / ((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2)
  simpa only [comp_ofComplex] using jp_eq_eis_ratio w

end V7

theorem V7.latticeCoordinate (z : ℂ) (hz : 0 < z.im) : V7.disc (V7.aa z) (V7.bb z) ≠ 0 ∧ (V7.jp z ≠ 0 → V7.jp z ≠ 1728 → deriv V7.jp z ≠ 0) := by
  let τ : ℍ := ⟨z, hz⟩
  change disc (aa (τ : ℂ)) (bb (τ : ℂ)) ≠ 0 ∧ (jp (τ : ℂ) ≠ 0 → jp (τ : ℂ) ≠ 1728 → deriv jp (τ : ℂ) ≠ 0)
  refine ⟨by rw [disc_eq_modularDiscriminant]; exact discriminant_ne_zero τ, ?_⟩
  intro h0 h1728
  rw [jp_eq_eis_ratio] at h0 h1728
  have h4 : E₄ τ ≠ 0 := by
    intro h
    simp [h] at h0
  have h6 : E₆ τ ≠ 0 := by
    intro h
    apply h1728
    simp [h, h4]
  rw [(jp_hasDerivAt_eis τ).deriv]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) scaled_nonzero) (pow_ne_zero _ h4)) h6)) (eis_den_ne_zero τ)
