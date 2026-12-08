import Lemmas.ExactOfGap
import Lemmas.ExteriorChain
import Lemmas.FormDimension
namespace E6InstantonComplex
noncomputable section
theorem pencilRealRankCap (hG : Module.finrank ℝ e6u1Subspace = 79) (hgap : ∀ (x : V) (w : Form 1), w ∈ (d0 x).rangeᗮ → (20/27:ℝ) * ‖x‖^2 * ‖w‖^2 ≤ ‖d1 x w‖^2) (x : V) : Module.finrank ℝ (d2 x).range ≤ 1299 := by
  by_cases hx : x = 0
  · subst x
    have hw : wedge1 (k := 2) 0 = 0 := by ext w t; simp [wedge1]
    have hz : d2 0 = 0 := by ext1 w; change Q3.orthogonalProjectionOnto (wedge1 0 (w : Form 2)) = 0; rw [hw]; simp
    rw [hz,LinearMap.range_zero]; simp
  have h1 := exactOfGap _ _ (chainLeft x).1 (c := (20/27:ℝ)*‖x‖^2) (by have := norm_pos_iff.mpr hx; positivity) (hgap x)
  have d0b := (d0 x).finrank_range_le
  have hA := (d1 x).finrank_range_add_finrank_ker
  have hB := (d2 x).finrank_range_add_finrank_ker
  rw [h1] at hA
  have hm := Submodule.finrank_mono (chainLeft x).2
  have hQ := e6u1Subspace.finrank_add_finrank_orthogonal
  change Module.finrank ℝ e6u1Subspace + Module.finrank ℝ Q2 = _ at hQ
  rw [formFinrank 0] at d0b
  rw [formFinrank 1] at hA
  rw [hG,formFinrank 2] at hQ
  norm_num [Nat.choose_two_right] at d0b hA hQ
  omega
end
end E6InstantonComplex
