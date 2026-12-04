import Lemmas.CMIdealOrbit
open UpperHalfPlane Filter
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private lemma cmSecant {x y : ℂ} {R:ℝ} (hx : ‖x‖≤R) (hy : ‖y‖≤R) (n:ℕ) : ‖x^(n+1)-y^(n+1)‖ ≤ (n+1:ℕ)*R^n*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1+1)-y^(n+1+1) = x*(x^(n+1)-y^(n+1))+(x-y)*y^(n+1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    calc
      _ ≤ R*((n+1:ℕ)*R^n*‖x-y‖) + ‖x-y‖*R^(n+1) := add_le_add (mul_le_mul hx ih (norm_nonneg _) ((norm_nonneg _).trans hx)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _))
      _ = _ := by push_cast; ring
private theorem cmLaurentInjective {c : ℕ → ℂ} {R : ℝ} (hR:0<R) (hm : HasSum (fun n => ‖c n‖*(n+1:ℕ)*R^n) (1/R^2)) {x y A B : ℂ} (hx0:x≠0) (hy0:y≠0) (hx:‖x‖<R) (hy:‖y‖<R) (hA:HasSum (fun n => c n * x^(n+1)) A) (hB:HasSum (fun n => c n*y^(n+1)) B) (h:x⁻¹+A=y⁻¹+B) : x=y := by
  by_contra hne
  have HB := (hA.sub hB).norm_le_of_bounded (hm.mul_right ‖x-y‖) (fun n => by
    rw [←mul_sub,norm_mul]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (cmSecant hx.le hy.le n) (norm_nonneg (c n)))
  have he : A-B=y⁻¹-x⁻¹ := by linear_combination h
  rw [he,inv_sub_inv hy0 hx0,norm_div,norm_mul] at HB
  have hxy := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hxy' := mul_pos (norm_pos_iff.mpr hy0) (norm_pos_iff.mpr hx0)
  have hmul := mul_lt_mul'' hy hx (norm_nonneg _) (norm_nonneg _)
  have hh := (div_le_iff₀ hxy').mp HB
  field_simp [hR.ne'] at hh
  nlinarith only [hh,hmul]
/-- The absolute first moment of the positive Laurent tail at the elliptic point suffices for height-one orbit separation. -/
theorem cmHighOfMoment (d : ℂ) (c : ℕ → ℂ) (hS : ∀ z : ℍ, let q := Function.Periodic.qParam 1 z; HasSum (fun n => c n*q^(n+1)) (jp z-q⁻¹-d)) (hm : let R := Real.exp (-2*Real.pi); HasSum (fun n => ‖c n‖*(n+1:ℕ)*R^n) (1/R^2)) : CMHighSeparation := by
  intro z w hz hw h
  let Q := Function.Periodic.qParam 1
  let R := Real.exp (-2*Real.pi)
  have bound (u : ℍ) (hu : 1<u.im) : ‖Q u‖ < R := by simpa [Q,R] using (Function.Periodic.norm_qParam_lt_iff (by norm_num : (0:ℝ)<1) 1 u).mpr hu
  have hn (u:ℍ) : Q u ≠ 0 := Function.Periodic.qParam_ne_zero _
  have he := cmLaurentInjective (Real.exp_pos _) hm (hn z) (hn w) (bound z hz) (bound w hw) (hS z) (hS w) (by change (Q z)⁻¹+(jp z-(Q z)⁻¹-d)=(Q w)⁻¹+(jp w-(Q w)⁻¹-d); linear_combination h)
  change Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z:ℂ)/1) = Complex.exp (2*(Real.pi:ℂ)*Complex.I*(w:ℂ)/1) at he
  simp only [div_one] at he
  obtain ⟨n,hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨ModularGroup.T ^ (-n), UpperHalfPlane.ext ?_⟩
  rw [ModularGroup.coe_T_zpow_smul_eq]; push_cast
  apply mul_left_cancel₀ (show 2*(Real.pi:ℂ)*Complex.I ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  linear_combination hn'
end
end V7
