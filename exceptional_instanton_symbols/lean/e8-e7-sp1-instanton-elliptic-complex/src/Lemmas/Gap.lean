import Lemmas.Model

namespace E8E7Sp1InstantonComplex

/-- A finite-dimensional real symbol complex exact in the middle has a uniform
quadratic lower bound on the orthogonal complement of the incoming image. -/
theorem uniform_gap_of_symbol_exactness
    {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : X →ₗ[ℝ] E →ₗ[ℝ] F) (B : X →ₗ[ℝ] F →ₗ[ℝ] G)
    (hex : ∀ x ≠ 0, (B x).ker ≤ (A x).range) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : X) (y : F), y ∈ (A x).rangeᗮ →
      c * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖B x y‖ ^ 2 := by
  classical
  let S : Set (X × F) := (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∩
    {p | ∀ t : E, inner ℝ (A p.1 t) p.2 = 0}
  have hclosed : IsClosed {p : X × F | ∀ t : E, inner ℝ (A p.1 t) p.2 = 0} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro t
    apply isClosed_eq _ continuous_const
    have h : Continuous (fun p : X × F => A p.1 t) :=
      (A.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_const
    exact h.inner continuous_snd
  have hcompact : IsCompact S :=
    ((isCompact_sphere (0 : X) 1).prod (isCompact_sphere (0 : F) 1)).inter_right hclosed
  let f : X × F → ℝ := fun p => ‖B p.1 p.2‖ ^ 2
  have hfcont : Continuous f := by
    have h : Continuous (fun p : X × F => B p.1 p.2) :=
      (B.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd
    exact h.norm.pow 2
  have hpos : ∀ p ∈ S, 0 < f p := by
    intro p hp
    have hx : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1.1
    have hy : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1.2
    have hx0 : p.1 ≠ 0 := by intro h; simp [h] at hx
    have hy0 : p.2 ≠ 0 := by intro h; simp [h] at hy
    apply pow_pos (norm_pos_iff.mpr _) 2
    intro hz
    obtain ⟨t, ht⟩ := hex p.1 hx0 (LinearMap.mem_ker.mpr hz)
    apply hy0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa only [ht] using hp.2 t
  obtain ⟨c, hc, hlow⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ f p := by
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hm⟩ := hcompact.exists_isMinOn hS hfcont.continuousOn
      exact ⟨f p, hpos p hp, isMinOn_iff.mp hm⟩
    · exact ⟨1, zero_lt_one, fun p hp => (hS ⟨p, hp⟩).elim⟩
  refine ⟨c, hc, ?_⟩
  intro x y hxy
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy
  have huv : (u, v) ∈ S := by
    refine ⟨⟨mem_sphere_zero_iff_norm.mpr hu, mem_sphere_zero_iff_norm.mpr hv⟩, ?_⟩
    intro t
    have h := (Submodule.mem_orthogonal _ _).mp hxy _ ((A x).mem_range_self t)
    simp [u, v, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h]
  have hxu : ‖x‖ • u = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  have hyv : ‖y‖ • v = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
  have hscale : ‖B x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 * f (u, v) := by
    calc
      ‖B x y‖ ^ 2 = ‖B (‖x‖ • u) (‖y‖ • v)‖ ^ 2 := by rw [hxu, hyv]
      _ = _ := by simp [f, LinearMap.smul_apply, norm_smul, mul_pow]; ring
  rw [hscale]
  calc
    c * ‖x‖ ^ 2 * ‖y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 * c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow (u,v) huv) (by positivity)

theorem uniform_gap (hl : SymbolLinear) (he : ForwardExact) : GapStatement := by
  obtain ⟨A, B, _, hA, hB, _⟩ := hl
  obtain ⟨c, hc, hgap⟩ := uniform_gap_of_symbol_exactness A B (fun x hx => by
    rw [hB, hA, (he x hx).2.2.1])
  refine ⟨c, hc, ?_⟩
  intro x y hy
  rw [L2, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [← hA] at hy
  simpa only [hB] using hgap x y hy

end E8E7Sp1InstantonComplex
