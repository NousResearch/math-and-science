import Lemmas.F4Projector
namespace F4InstantonComplex
theorem frame_three_of_range_cubic (hr : LinearMap.range frame3 = W3) (hc : ∀ x, (32:ℝ) • frame3 (frame3 x) - frame3 (frame3 (frame3 x)) = (192:ℝ) • frame3 x) : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3 := by
  have hs : LinearMap.adjoint frame3 = frame3 := by
    simp only [frame3,map_sum,LinearMap.adjoint_comp,LinearMap.adjoint_adjoint,frame2_selfadjoint,LinearMap.comp_assoc]
  have hk : W3ᗮ = LinearMap.ker frame3 := by rw [← hr,LinearMap.orthogonal_range,hs]
  apply LinearMap.ext; intro x
  let p := W3.orthogonalProjectionOnto x
  have mem : (p : Form 3) ∈ LinearMap.range frame3 := hr.symm ▸ p.property
  obtain ⟨y,hy⟩ := mem
  have hz : frame3 (x-(p:Form 3)) = 0 := LinearMap.mem_ker.mp (hk ▸ W3.sub_starProjection_mem_orthogonal x)
  rw [map_sub,sub_eq_zero] at hz
  change (32:ℝ) • frame3 x - frame3 (frame3 x) = (192:ℝ) • (p:Form 3)
  rw [hz,← hy]
  exact hc y
end F4InstantonComplex
