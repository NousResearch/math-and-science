import Lemmas.TentKernelDecay
open Complex Filter Set Topology
namespace V7
noncomputable def tentW (Y t:ℝ) (z:ℂ) := (Y:ℂ)^(z-1)*tentK (z-1-t*I)
noncomputable def tentF {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (Y t:ℝ) (z:ℂ) := (-deriv χ.LFunction z/χ.LFunction z)*tentW Y t z
lemma tentKDiff : Differentiable ℂ tentK := by
  have hd : Differentiable ℂ (dslope cexp 0) := differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem (f:=𝓝 (0:ℂ)))).2 differentiable_exp.differentiableOn)
  have he : tentK = fun z : ℂ => (dslope cexp 0 z)^2 * cexp (-z) := by
    funext z; rcases eq_or_ne z 0 with rfl|hz
    · simp [tentK,dslope_same]
    · rw [tentK,ite_eq_right hz,dslope_of_ne _ hz,slope_def_field,sub_zero,exp_zero,exp_neg];field_simp [exp_ne_zero z,hz];ring
  rw [he];exact (hd.pow 2).mul (differentiable_exp.comp differentiable_id.neg)
theorem tentPoleRemoval {q : ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (H : ∀ z:ℂ, 1/2<z.re → (χ≠1 ∨ z≠1) → χ.LFunction z ≠ 0) (hχ : q=1 ∨ χ≠1) {Y t:ℝ} (hy:0<Y) : ∃ g:ℂ→ℂ, (∀ z:ℂ, 1/2<z.re → DifferentiableAt ℂ g z) ∧ ∀ z:ℂ, 1/2<z.re → z≠1 → g z = tentF χ Y t z - (if q=1 then tentW Y t 1 else 0)/(z-1) := by
  have dw : Differentiable ℂ (tentW Y t) := ((differentiable_id.sub_const 1).const_cpow (Or.inl (by exact_mod_cast hy.ne'))).mul (tentKDiff.comp ((differentiable_id.sub_const 1).sub_const _))
  by_cases hq:q=1
  · subst q; simp only [ite_true, DirichletCharacter.LFunction_modOne_eq] at H ⊢
    have hn (z:ℂ) (hz:1/2<z.re) : zetaReg z≠0 := by
      by_cases h:z=1
      · simp [zetaReg,h]
      · rw [zetaReg,Function.update_of_ne h]; exact mul_ne_zero (sub_ne_zero.mpr h) (H z hz (Or.inr h))
    refine ⟨fun z => (-deriv zetaReg z / zetaReg z)*tentW Y t z + dslope (tentW Y t) 1 z, ?_, ?_⟩
    · intro z hz; apply DifferentiableAt.add
      · exact ((zetaRegDiff.deriv z).neg.div (zetaRegDiff z) (hn z hz)).mul (dw z)
      · exact (differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem (f:=𝓝 (1:ℂ)))).2 dw.differentiableOn)) z
    · intro z hz h; have he : zetaReg =ᶠ[𝓝 z] (fun s => (s-1)*riemannZeta s) := by filter_upwards [isOpen_ne.mem_nhds h] with s hs;exact Function.update_of_ne hs _ _
      have de : deriv zetaReg z = riemannZeta z + (z-1)*deriv riemannZeta z := by
        rw [he.deriv_eq,deriv_fun_mul (c:=fun z:ℂ=>z-1) (d:=riemannZeta) (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta h)];simp
      dsimp only; rw [tentF,DirichletCharacter.LFunction_modOne_eq,de,he.eq_of_nhds,dslope_of_ne _ h,slope_def_field];field_simp [H z hz (Or.inr h),sub_ne_zero.mpr h];ring
  · have hh:=hχ.resolve_left hq; have dL: Differentiable ℂ χ.LFunction := fun z => χ.differentiableAt_LFunction z (Or.inr hh)
    refine ⟨tentF χ Y t, fun z hz => ((dL.deriv z).neg.div (dL z) (H z hz (Or.inl hh))).mul (dw z), ?_⟩
    simp [hq]
end V7
