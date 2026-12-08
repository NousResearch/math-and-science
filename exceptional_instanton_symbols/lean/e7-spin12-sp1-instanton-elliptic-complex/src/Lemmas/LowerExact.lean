import Lemmas.First
import Lemmas.Chain
import Lemmas.Dimensions
import Lemmas.SplitTransport
import Lemmas.Grading
import Lemmas.LowestWeight
import Lemmas.AxisSymmetry
import Lemmas.Hyperplane
import Lemmas.Compact
namespace E7Spin12Sp1InstantonComplex
theorem lower_bounds (z : Fin 64 → ℂ) (hz : z ≠ 0) : 63 ≤ cRank C2a z ∧ 1884 ≤ cRank C3a z := by
  obtain ⟨hi,g2,g3,_⟩ := split_grading
  constructor
  · apply lowest_weight C2a hi g2 _ z hz
    intro i; have h := hyperplane_rank C2a i
    rw [split_two.2.1,(axis_symmetry i).1,split_two.2.2] at h; norm_num [Nat.choose] at h; omega
  · apply lowest_weight C3a hi g3 _ z hz
    intro i; have h := hyperplane_rank C3a i
    rw [cubic_ranks.2.1,(axis_symmetry i).2.1,cubic_ranks.2.2] at h; norm_num [Nat.choose] at h; omega
theorem exact_through_two (x : V) (hx : x ≠ 0) : (d1 x).ker = (d0 x).range ∧ (d2 x).ker = (d1 x).range ∧ Module.finrank ℝ (d1 x).range = 63 ∧ Module.finrank ℝ (d2 x).range = 1884 := by
  obtain ⟨z,hz,h1,h2,_⟩ := split_transport x hx
  obtain ⟨b1,b2⟩ := lower_bounds z hz
  obtain ⟨c0,c1,_⟩ := chain_zero x
  obtain ⟨_,_,n2,_,_,_⟩ := numeric_dims
  have r0 := (d0 x).finrank_range_add_finrank_ker
  have r1 := (d1 x).finrank_range_add_finrank_ker
  have r2 := (d2 x).finrank_range_add_finrank_ker
  rw [d0_injective x hx,finrank_bot,form_dimensions] at r0
  rw [form_dimensions] at r1
  norm_num [Nat.choose] at r0 r1
  have ea := (Submodule.eq_of_le_of_finrank_le c0 (by omega)).symm
  have eb := (Submodule.eq_of_le_of_finrank_le c1 (by omega)).symm
  rw [ea] at r1; rw [eb] at r2
  exact ⟨ea,eb,by omega,by omega⟩
theorem uniform_gap : Gap := compact_gap fun x hx => (exact_through_two x hx).2.1
end E7Spin12Sp1InstantonComplex
