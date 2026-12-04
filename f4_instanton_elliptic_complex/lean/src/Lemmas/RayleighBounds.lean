import Lemmas.MiddlePolynomial
namespace F4InstantonComplex
set_option maxRecDepth 8192 in
theorem spectral_consequences (ξ : V) (hf : fiberFacts ξ) (hk : ξ ≠ 0 → LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ)) : (L2 ξ).comp (evalTrialityPoly (‖ξ‖^2) (jdet (toAlbert ξ)) (L2 ξ)) = 0 ∧ (∀ w : Q2, w ∈ (LinearMap.range (d1 ξ))ᗮ → 3/8*‖ξ‖^2*‖w‖^2 ≤ @inner ℝ Q2 _ (L2 ξ w) w) ∧ (∀ w : Q2, @inner ℝ Q2 _ (L2 ξ w) w ≤ 7/8*‖ξ‖^2*‖w‖^2) := by
  classical
  let n := Module.finrank ℝ Q2
  have hs : (L2 ξ).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self _
  let b := hs.eigenvectorBasis (n:=n) rfl
  let m := hs.eigenvalues (n:=n) rfl
  have eig (i : Fin n) : L2 ξ (b i) = m i • b i := Module.End.mem_eigenspace_iff.mp (hs.hasEigenvector_eigenvectorBasis (n:=n) rfl i).1
  have fv (i : Fin n) := hf.2 (m i) ⟨b i,b.toBasis.ne_zero i,eig i⟩
  have quad (w : Q2) : @inner ℝ Q2 _ (L2 ξ w) w = ∑ i, m i * (b.repr w i)^2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply,show b.repr (L2 ξ w) i = m i * b.repr w i from hs.eigenvectorBasis_apply_self_apply rfl w i]
    ring
  have parseval (w : Q2) : ‖w‖^2 = ∑ i, (b.repr w i)^2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map, PiLp.inner_apply]
    simp [pow_two]
  refine ⟨b.toBasis.ext (fun i => ?_), ?_, ?_⟩
  · change L2 ξ (evalTrialityPoly (‖ξ‖^2) (jdet (toAlbert ξ)) (L2 ξ) (b i)) = 0
    rw [evalTrialityPoly_apply_of_eigenvector _ _ _ _ _ (eig i), map_smul,eig]
    by_cases h : m i = 0
    · simp [h]
    · simp [(fv i h).1]
  · intro w hw
    rw [quad,parseval,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : m i = 0
    · by_cases hx : ξ = 0
      · simp [hx,h]
      · have hb : b i ∈ LinearMap.ker (L2 ξ) := by rw [LinearMap.mem_ker, eig,h,zero_smul]
        have hker : LinearMap.ker (L2 ξ) = LinearMap.range (d1 ξ) := (LinearMap.ker_adjoint_comp_self (d2 ξ)).trans (hk hx)
        have hz := ((LinearMap.range (d1 ξ)).mem_orthogonal w).mp hw (b i) (hker ▸ hb)
        simp [b.repr_apply_apply,hz]
    · exact mul_le_mul_of_nonneg_right (fv i h).2.1 (sq_nonneg _)
  · intro w
    rw [quad,parseval,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases h : m i = 0
    · rw [h]; positivity
    · exact (fv i h).2.2
end F4InstantonComplex
