import Mathlib

theorem E6InstantonComplex.exactOfGap {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Submodule ℝ E) (A : E →ₗ[ℝ] F) (h : S ≤ A.ker) {c : ℝ} (hc : 0 < c) (hg : ∀ v ∈ Sᗮ, c * ‖v‖^2 ≤ ‖A v‖^2) : A.ker = S := by
  refine le_antisymm ?_ h
  intro x hx
  let p := S.orthogonalProjectionOnto x
  have hp : (p : E) ∈ S := p.property
  have hk : A (x - (p : E)) = 0 := A.ker.sub_mem hx (h hp)
  have he := hg (x - (p : E)) (S.sub_starProjection_mem_orthogonal x)
  rw [hk, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  have hz : x - (p : E) = 0 := by
    by_contra hn
    exact (not_lt_of_ge he) (mul_pos hc (pow_pos (norm_pos_iff.mpr hn) 2))
  exact (sub_eq_zero.mp hz) ▸ hp
