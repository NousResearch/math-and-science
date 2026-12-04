import Mathlib
namespace F4InstantonComplex
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem block_cubic_value (C : Matrix ι ι ℝ) (a b z : ℝ)
    (hc : C * (C * ((a+b) • 1 - C)) = (a*b) • C)
    (x : ι → ℝ) (hx : x ≠ 0) (he : C.mulVec x = z • x) (hz : z ≠ 0) : z = a ∨ z = b := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M.mulVec x) hc
  simp only [← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,he,← sub_smul,mulVec_smul,smul_smul] at h
  have h' : (z*(a+b-z)*z-a*b*z) • x = 0 := by rw [sub_smul,sub_eq_zero]; convert h using 2; ring
  have k := (smul_eq_zero.mp h').resolve_right hx
  have k' : z*(z-a)*(z-b)=0 := by linarith only [show z*(z-a)*(z-b) = -(z*(a+b-z)*z-a*b*z) by ring,k]
  rcases mul_eq_zero.mp k' with h | h
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz))
  · exact Or.inr (sub_eq_zero.mp h)
theorem block_trace_rank (C : Matrix ι ι ℝ) (a b : ℝ) (hab : a*b ≠ 0)
    (hc : C * (C * ((a+b) • 1 - C)) = (a*b) • C)
    (ht : (C * ((a+b) • 1 - C)).trace = 8*a*b) : Module.finrank ℝ (LinearMap.range (Matrix.toLin' C)) = 8 := by
  let D : Matrix ι ι ℝ := (a+b) • 1-C
  let F := Matrix.toLin' C
  let G := Matrix.toLin' D
  have comm : D*C=C*D := by simp [D,sub_mul,mul_sub]
  have t : C*D*C = (a*b) • C := by rw [mul_assoc,comm]; exact hc
  have t' := congrArg (fun M : Matrix ι ι ℝ => Matrix.toLin' M) t
  simp only [Matrix.toLin'_mul, map_smul] at t'
  have restr : F.rangeRestrict.comp (G.comp F.range.subtype) = (a*b) • LinearMap.id := by
    apply LinearMap.ext; rintro ⟨_,x,rfl⟩; apply Subtype.ext; exact LinearMap.congr_fun t' x
  have tr := LinearMap.trace_comp_comm' F.rangeRestrict (G.comp F.range.subtype)
  rw [restr,map_smul,LinearMap.trace_id,smul_eq_mul] at tr
  have left : (G.comp F.range.subtype).comp F.rangeRestrict = Matrix.toLin' (C*D) := by rw [← comm, Matrix.toLin'_mul]; rfl
  rw [left,LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)] at tr
  have conv (M : Matrix ι ι ℝ) : LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) (Matrix.toLin' M) = M := Matrix.toLin'.symm_apply_apply M
  rw [conv,ht] at tr
  have d : (Module.finrank ℝ F.range : ℝ) = 8 := by apply mul_left_cancel₀ hab; linarith only [tr]
  exact_mod_cast d
end F4InstantonComplex
