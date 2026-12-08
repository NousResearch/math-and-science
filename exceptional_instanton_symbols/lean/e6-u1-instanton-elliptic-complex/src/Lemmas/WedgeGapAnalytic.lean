import Lemmas.WedgeComponent
namespace E6InstantonComplex
noncomputable section
private theorem gramRayleigh {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (T : Module.End ℝ X) (hs : T.IsSymmetric) (hc : wgP T = 0) (p : X) : ‖p‖^2 ≤ (6/5:ℝ) * inner ℝ p (T p) := by
  classical
  let B := hs.eigenvectorBasis rfl
  let μ := hs.eigenvalues rfl
  have he (i) : T (B i) = μ i • B i := hs.apply_eigenvectorBasis rfl i
  have hroot (i) : (3 * μ i - 5) * (27 * μ i - 29) * (6 * μ i - 5) = 0 := by
    have hf (a b : ℝ) : ((a • T - b • LinearMap.id : Module.End ℝ X) (B i)) = (a * μ i - b) • B i := by simp [he,sub_smul,smul_smul]
    have hp := LinearMap.congr_fun hc (B i)
    simp only [wgP,Module.End.mul_apply,hf,map_smul,smul_smul,LinearMap.zero_apply] at hp
    rcases smul_eq_zero.mp hp with h | h
    · simpa [mul_assoc] using h
    · exact (B.toBasis.ne_zero i h).elim
  have hlo (i) : (5:ℝ)/6 ≤ μ i := by
    rcases mul_eq_zero.mp (hroot i) with h | h
    · rcases mul_eq_zero.mp h with h | h <;> linarith
    · linarith
  rw [← real_inner_self_eq_norm_sq,← B.sum_inner_mul_inner p p,← B.sum_inner_mul_inner p (T p),Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _; rw [← hs (B i) p,he,real_inner_smul_left,real_inner_comm p (B i)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hlo i)) (sq_nonneg (inner ℝ p (B i)))]
theorem wedgeProjection_of_frame (hc : WedgeFrameIdentity) (y : Form 3) : ‖W3.orthogonalProjectionOnto y‖^2 ≤ (6/5:ℝ) * ∑ i, ‖(wedgeGramSlice i).adjoint (W3.orthogonalProjectionOnto y)‖^2 := by
  let p := W3.orthogonalProjectionOnto y
  have hs : wedgeGramFrame.IsSymmetric := by
    intro a b; simp only [wedgeGramFrame,LinearMap.sum_apply,LinearMap.comp_apply,sum_inner,inner_sum]; apply Finset.sum_congr rfl; intro i _
    exact ((wedgeGramSlice i).adjoint_inner_right ((wedgeGramSlice i).adjoint a) b).symm.trans ((wedgeGramSlice i).adjoint_inner_left ((wedgeGramSlice i).adjoint b) a)
  have he : inner ℝ p (wedgeGramFrame p) = ∑ i, ‖(wedgeGramSlice i).adjoint p‖^2 := by
    simp only [wedgeGramFrame,LinearMap.sum_apply,inner_sum,LinearMap.comp_apply]; apply Finset.sum_congr rfl; intro i _; rw [← LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
  exact he ▸ gramRayleigh wedgeGramFrame hs hc p
/-- There are no exterior-algebra hypotheses: only the two fixed Albert Gram estimates remain. -/
theorem gramGapTwo_of_certificates (hf : WedgeFrameIdentity) (ξ : V) (ht : ∀ a : Form 1, ‖e6u1Subspace.orthogonalProjectionOnto (wedge1 ξ a)‖^2 ≤ (7/27:ℝ)*‖ξ‖^2*‖a‖^2) (v : Q2) (hv : v ∈ (d1 ξ).rangeᗮ) : (17/45:ℝ)*‖ξ‖^2*‖v‖^2 ≤ ‖d2 ξ v‖^2 := by
  have hctr : (wedge1 (k := 1) ξ).adjoint (v : Form 2) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ),LinearMap.adjoint_inner_right,← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v]; apply (Submodule.mem_orthogonal _ _).mp hv; exact ⟨_,rfl⟩
  have hn := wedgeTwo_norm_identity ξ (v : Form 2)
  rw [hctr,norm_zero] at hn
  have hp := wedgeProjection_of_frame hf (wedge1 ξ (v : Form 2))
  have hb : (∑ i, ‖(wedgeGramSlice i).adjoint (W3.orthogonalProjectionOnto (wedge1 ξ (v : Form 2)))‖^2) ≤ (14/27:ℝ)*(‖ξ‖^2*‖(v : Form 2)‖^2) := by
    simp_rw [wedgeComponent,norm_neg]
    refine (Finset.sum_le_sum (fun i _ => ht ((wedge1 (k := 1) (eVec i)).adjoint (v : Form 2)))).trans ?_
    rw [← Finset.mul_sum,wedgeHSNorm]; apply le_of_eq; ring
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection (wedge1 ξ (v : Form 2)) W3
  change (17/45:ℝ)*‖ξ‖^2*‖(v : Form 2)‖^2 ≤ ‖W3ᗮ.orthogonalProjectionOnto (wedge1 ξ (v : Form 2))‖^2
  linarith only [hn,hp,hb,hpy]
end
end E6InstantonComplex
