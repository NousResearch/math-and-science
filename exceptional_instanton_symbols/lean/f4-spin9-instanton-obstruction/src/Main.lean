import Lemmas.CliffSkew
import Lemmas.SpinDim
import Lemmas.SpinBase
import Lemmas.WedgeTop
import Lemmas.NoSimple
import Lemmas.RankD1

namespace F4Spin9InstantonObstruction

/-- The degree-two symbol on the Cayley plane has 69-dimensional cohomology at every nonzero covector. -/
theorem main_theorem :
    (∀ a b : Fin 9, ∀ r c : Fin 16,
      ∑ k : Fin 16, (gamma9 a r k * gamma9 b k c + gamma9 b r k * gamma9 a k c) =
        if a = b ∧ r = c then 2 else 0) ∧
    (∀ g : Fin 36, ∀ r c : Fin 16, spin9Entry g r c = -spin9Entry g c r) ∧
    Module.finrank ℝ spin9Subspace = 36 ∧
    Module.finrank ℝ Q2 = 84 ∧
    Module.finrank ℝ W3 = 560 ∧
    Module.finrank ℝ Q3 = 0 ∧
    (∀ ξ : V, ξ ≠ 0 →
      Module.finrank ℝ (LinearMap.range (d1 ξ)) = 15 ∧
      Module.finrank ℝ (LinearMap.ker (d2 ξ)) = 84 ∧
      LinearMap.ker (d2 ξ) ≠ LinearMap.range (d1 ξ)) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) := by
  obtain ⟨f2, f3⟩ := formDimensions
  have q2 : Module.finrank ℝ Q2 = 84 := by
    change Module.finrank ℝ (spin9Subspaceᗮ) = 84
    have h := spin9Subspace.finrank_add_finrank_orthogonal
    rw [spinDim, f2] at h
    omega
  have w3 : Module.finrank ℝ W3 = 560 := by rw [wedgeTop]; simpa using f3
  have bot3 : Q3 = ⊥ := by simp [Q3, wedgeTop]
  have q3 : Module.finrank ℝ Q3 = 0 := by rw [bot3]; simp
  have dz (ξ : V) : d2 ξ = 0 := by
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    simpa [bot3] using (d2 ξ ω).property
  have kerDim (ξ : V) : Module.finrank ℝ (LinearMap.ker (d2 ξ)) = 84 := by
    rw [dz ξ, LinearMap.ker_zero]; simpa using q2
  have imageDim := rankD1 noSimple
  refine ⟨cliffSkew.1, cliffSkew.2, spinDim, q2, w3, q3, ?_, ?_⟩
  · intro ξ hξ
    refine ⟨imageDim ξ hξ, kerDim ξ, ?_⟩
    intro he
    have h := kerDim ξ
    rw [he, imageDim ξ hξ] at h
    contradiction
  · rintro ⟨c, hc, bound⟩
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : V)
    let S := (LinearMap.range (d1 ξ))ᗮ
    have hS : 0 < Module.finrank ℝ S := by
      have h := (LinearMap.range (d1 ξ)).finrank_add_finrank_orthogonal
      rw [imageDim ξ hξ, q2] at h
      change 0 < Module.finrank ℝ (LinearMap.range (d1 ξ))ᗮ
      omega
    let _ : Nontrivial S := Module.nontrivial_of_finrank_pos hS
    obtain ⟨ω, hω⟩ := exists_ne (0 : S)
    have hp : 0 < c * ‖ξ‖ ^ 2 * ‖(ω : Q2)‖ ^ 2 := by
      have h1 := norm_pos_iff.mpr hξ
      have h2 : 0 < ‖(ω : Q2)‖ := norm_pos_iff.mpr (fun hz => hω (Submodule.coe_eq_zero.mp hz))
      exact mul_pos (mul_pos hc (pow_pos h1 2)) (pow_pos h2 2)
    apply (not_le_of_gt hp)
    simpa [L2, dz ξ] using bound ξ (ω : Q2) ω.property

end F4Spin9InstantonObstruction
