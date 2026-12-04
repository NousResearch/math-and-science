import Lemmas.AbelHalfPlane
open Complex Set MeasureTheory Filter Topology Asymptotics
namespace V7
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1
theorem zetaRegDiff : Differentiable ℂ zetaReg := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c:=(1:ℂ)) (univ_mem (f:=𝓝 (1:ℂ)))).mp
  constructor
  · apply DifferentiableOn.congr (f:=fun s => (s-1)*riemannZeta s)
    · intro z hz; apply DifferentiableAt.differentiableWithinAt; exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz.2))
    · intro z hz; exact Function.update_of_ne hz.2 _ _
  · apply continuousAt_iff_punctured_nhds.mpr; rw [show zetaReg 1 = 1 by simp [zetaReg]]
    apply riemannZeta_residue_one.congr'; filter_upwards [self_mem_nhdsWithin] with z hz
    simp [zetaReg, Function.update_of_ne (show z ≠ 1 from hz)]
noncomputable def fractC (t : ℝ) : ℂ := (Int.fract t : ℝ)
theorem fractB (t : ℝ) : ‖fractC t‖ ≤ 1 := by simp [fractC,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg t), (Int.fract_lt_one t).le]
@[fun_prop] theorem fractM : Measurable fractC := Complex.continuous_ofReal.measurable.comp measurable_fract

theorem zetaAbelRight (s : ℂ) (hs : 1 < s.re) : riemannZeta s = s*((s-1)⁻¹-abelInt fractC s) := by
  let χ : DirichletCharacter ℂ 1 := 1
  have he : (fun n : ℕ => χ (n:ZMod 1)) = fun _ => (1:ℂ) := DirichletCharacter.modOne_eq_one
  have hf : riemannZeta s = s*∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ)*(t:ℂ)^(-(s+1)) := by
    rw [← DirichletCharacter.LFunction_modOne_eq (χ:=χ), χ.LFunction_eq_LSeries hs]
    have H := LSeries_eq_mul_integral' (fun _ : ℕ => (1:ℂ)) (r:=1) zero_le_one hs (by
      apply IsBigO.of_bound 1; filter_upwards with n; simp [Nat.card_Icc])
    rw [he,H]; simp [Nat.card_Icc]
  rw [hf]; congr 1
  have he' : ∀ t ∈ Ioi (1:ℝ), (⌊t⌋₊ : ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) - fractC t * (t:ℂ)^(-(s+1)) := by
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have he'' : (t:ℂ)^(-s) = (t:ℂ)*(t:ℂ)^(-(s+1)) := by
      conv_lhs => rw [show -s = 1 + -(s+1) by ring, Complex.cpow_add _ _ (by exact_mod_cast ht'.ne'), Complex.cpow_one]
    rw [he'']; unfold fractC Int.fract; rw [← Int.natCast_floor_eq_floor ht'.le]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi he']
  have hi := integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) (by norm_num : (0:ℝ)<1)
  have hg : IntegrableOn (fun t : ℝ => fractC t * (t:ℂ)^(-(s+1))) (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re+1)< -1) (by norm_num : (0:ℝ)<1)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]; simp only [neg_re,add_re,one_re]; exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (fractB t)
  rw [integral_sub hi hg, integral_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) (by norm_num : (0:ℝ) < 1)]
  simp [abelInt]; rw [show -s+1 = -(s-1) by ring, neg_div_neg_eq, one_div]

theorem zetaRegAbel (s : ℂ) (hs : 0 < s.re) : zetaReg s = s - (s-1)*s*abelInt fractC s := by
  let U := {z : ℂ | 0 < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun z => z - (z-1)*z*abelInt fractC z) U := by
    intro z hz; exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul (abelDiff fractM fractB z hz))).differentiableWithinAt
  have ha : zetaReg =ᶠ[𝓝 (2:ℂ)] (fun z => z - (z-1)*z*abelInt fractC z) := by
    have H : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [H] with z hz
    have hz' : 1 < z.re := hz
    have hn : z ≠ 1 := by intro e; simp [e] at hz'
    rw [zetaReg, Function.update_of_ne hn, zetaAbelRight z hz']; field_simp [sub_ne_zero.mpr hn]
  exact ((zetaRegDiff.differentiableOn.analyticOnNhd hu).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hu) (convex_halfSpace_re_gt 0).isPreconnected (z₀:=(2:ℂ)) (by simp [U]) ha) hs

theorem zetaRegGrowth (s : ℂ) (hs : 0 < s.re) : ‖zetaReg s‖ ≤ ‖s‖ + ‖s-1‖*‖s‖*(1/s.re) := by
  rw [zetaRegAbel s hs]; apply (norm_sub_le _ _).trans; simp only [norm_mul]; gcongr; exact abelBound fractB s hs
end V7
