import Lemmas.Frozen

namespace F4Sp3Sp1InstantonComplex

private theorem gap_maps : ∃ A : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Q3), ∃ B : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Form 1), (∀ x, A x = d2 x) ∧ (∀ x, B x = LinearMap.adjoint (d1 x)) := by
  let T (k : ℕ) : V →ₗ[ℝ] (Form k →ₗ[ℝ] Form (k+1)) := {
    toFun := wedge1
    map_add' := by
      intro x y; apply LinearMap.ext; intro v; ext i
      simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r x; apply LinearMap.ext; intro v; ext i
      simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm] }
  let A : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Q3) := ((T 2).compl₂ Q2.subtype).compr₂ Q3.orthogonalProjectionOnto.toLinearMap
  let C : V →ₗ[ℝ] (Form 1 →ₗ[ℝ] Q2) := (T 1).compr₂ Q2.orthogonalProjectionOnto.toLinearMap
  let B : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Form 1) := LinearMap.adjoint.toLinearMap.comp C
  exact ⟨A, B, fun _ => rfl, fun _ => rfl⟩

/-- A trivial joint kernel gives a uniform bound for the joint energy. -/
private theorem gap_bilin_bound {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (B : X →ₗ[ℝ] Y →ₗ[ℝ] W)
    (h : ∀ x y, x ≠ 0 → A x y = 0 → B x y = 0 → y = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, c * ‖x‖^2 * ‖y‖^2 ≤ ‖A x y‖^2 + ‖B x y‖^2 := by
  let f : X × Y → ℝ := fun p => ‖A p.1 p.2‖ ^ 2 + ‖B p.1 p.2‖ ^ 2
  let s := (Metric.sphere (0 : X) 1) ×ˢ (Metric.sphere (0 : Y) 1)
  have hf : Continuous f := (A.toContinuousBilinearMap.continuous₂.norm.pow 2).add (B.toContinuousBilinearMap.continuous₂.norm.pow 2)
  have hs : IsCompact s := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hp (p : X × Y) (hp : p ∈ s) : 0 < f p := by
    have hx : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
    have hy : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    have hx' : p.1 ≠ 0 := by intro e; simp [e] at hx
    have hy' : p.2 ≠ 0 := by intro e; simp [e] at hy
    by_cases hA : A p.1 p.2 = 0
    · have hB : B p.1 p.2 ≠ 0 := fun e => hy' (h _ _ hx' hA e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hB))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hA)) (sq_nonneg _)
  obtain ⟨c, hc, hlow⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ s, c ≤ f p := by
    by_cases hn : s.Nonempty
    · obtain ⟨p, hp', hm⟩ := hs.exists_isMinOn hn hf.continuousOn
      exact ⟨_, hp p hp', isMinOn_iff.mp hm⟩
    · exact ⟨1, zero_lt_one, fun p hp' => (hn ⟨p,hp'⟩).elim⟩
  have hscale (a b : ℝ) (x : X) (y : Y) : f (a • x, b • y) = (a^2 * b^2) * f (x,y) := by
    simp only [f, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨c, hc, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let x' := ‖x‖⁻¹ • x
  let y' := ‖y‖⁻¹ • y
  have hp' : (x',y') ∈ s := ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hy)⟩
  have hem := hscale ‖x‖ ‖y‖ x' y'
  have heX : ‖x‖ • x' = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  have heY : ‖y‖ • y' = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) _
  rw [heX, heY] at hem
  change _ ≤ f (x,y)
  rw [hem]
  calc c * ‖x‖^2 * ‖y‖^2 = (‖x‖^2 * ‖y‖^2) * c := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (hlow _ hp') (by positivity)

/-- Only exactness at Q2 is needed for the compactness argument. -/
theorem gap_of_q2_exact (h : ∀ x : V, x ≠ 0 → (d2 x).ker = (d1 x).range) : Gap := by
  obtain ⟨A, B, hA, hB⟩ := gap_maps
  obtain ⟨c, hc, hl⟩ := gap_bilin_bound A B (by
    intro x y hx ha hb
    rw [hA] at ha
    rw [hB] at hb
    have hR : y ∈ (d1 x).range := (h x hx) ▸ (LinearMap.mem_ker.mpr ha)
    have hO : y ∈ (d1 x).rangeᗮ := by rw [LinearMap.orthogonal_range]; exact hb
    have hi : y ∈ (d1 x).range ⊓ (d1 x).rangeᗮ := ⟨hR, hO⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hi
    exact hi)
  refine ⟨c, hc, fun x y hy => ?_⟩
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker] at hy
  simpa only [hA, hB, L2, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, hy, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hl x y

theorem compact_gap (h : Forward) : Gap := gap_of_q2_exact fun x hx => (h x hx).2.2.1

end F4Sp3Sp1InstantonComplex
