import Lemmas.Gap
import Lemmas.LowerExact
namespace E6Su6Sp1InstantonComplex
open private gap_bilin_bound gap_maps from Lemmas.Gap
theorem uniform_gap : Gap := by
  obtain ⟨A,B,hA,hB⟩ := gap_maps
  obtain ⟨c,hc,hl⟩ := gap_bilin_bound A B (by
    intro x y hx ha hb
    rw [hA] at ha
    rw [hB] at hb
    have hR : y ∈ (d1 x).range := (exact_through_two x hx).2.1 ▸ (LinearMap.mem_ker.mpr ha)
    have hO : y ∈ (d1 x).rangeᗮ := by rw [LinearMap.orthogonal_range]; exact hb
    have hi : y ∈ (d1 x).range ⊓ (d1 x).rangeᗮ := ⟨hR,hO⟩
    rwa [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at hi)
  refine ⟨c,hc,fun x y hy => ?_⟩
  rw [LinearMap.orthogonal_range,LinearMap.mem_ker] at hy
  simpa only [hA,hB,L2,LinearMap.comp_apply,LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,hy,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using hl x y
end E6Su6Sp1InstantonComplex
