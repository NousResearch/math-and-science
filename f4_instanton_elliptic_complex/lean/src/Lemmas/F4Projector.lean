import Lemmas.FrameSquare
import Lemmas.FrameRange
namespace F4InstantonComplex
theorem frame_two : frame2 = (12 : ℝ) • ambientProj f4Subspace := by
  apply LinearMap.ext; intro x
  let p := f4Subspace.orthogonalProjectionOnto x
  have hr (z : Form 2) : z ∈ f4Subspace → z ∈ LinearMap.range frame2 := by rw [frame2_range]; exact id
  obtain ⟨y,hy⟩ := hr p p.property
  have h1 : frame2 (p : Form 2) = (12:ℝ) • (p : Form 2) := by rw [← hy]; exact LinearMap.congr_fun frame2_square y
  have hk : f4Subspaceᗮ = LinearMap.ker frame2 := by rw [← frame2_range,LinearMap.orthogonal_range,frame2_selfadjoint]
  have orth (z : Form 2) : z ∈ f4Subspaceᗮ → frame2 z = 0 := by rw [hk]; exact id
  have h2 := orth (x-(p : Form 2)) (f4Subspace.sub_starProjection_mem_orthogonal x)
  rw [map_sub,sub_eq_zero] at h2
  exact h2.trans h1
end F4InstantonComplex
