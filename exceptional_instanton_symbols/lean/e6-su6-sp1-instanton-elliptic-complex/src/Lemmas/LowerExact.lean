import Lemmas.First
import Lemmas.Chain
import Lemmas.Dimensions
import Lemmas.SplitTransport
import Lemmas.DeletedTwo
import Lemmas.DeletedThree
import Lemmas.Grading
import Lemmas.LowestWeight
import Lemmas.AxisSymmetry
import Lemmas.Hyperplane
namespace E6Su6Sp1InstantonComplex
theorem exact_through_two (x : V) (hx : x ≠ 0) : (d1 x).ker = (d0 x).range ∧ (d2 x).ker = (d1 x).range ∧ Module.finrank ℝ (d1 x).range = 39 ∧ Module.finrank ℝ (d2 x).range = 703 := by
  obtain ⟨z,hz,h1,h2,_⟩ := split_transport x hx
  obtain ⟨hi,g2,g3,_⟩ := split_grading
  have b1 : 39 ≤ cRank C2a z := by
    apply lowest_weight C2a hi g2 _ z hz
    intro i; have h := hyperplane_rank C2a i; rw [split_two.2,(axis_symmetry i).1,deleted_two] at h; norm_num [Nat.choose] at h; omega
  have b2 : 703 ≤ cRank C3a z := by
    apply lowest_weight C3a hi g3 _ z hz
    intro i; have h := hyperplane_rank C3a i; rw [full_three,(axis_symmetry i).2.1,deleted_three] at h; norm_num [Nat.choose] at h; omega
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
  rw [ea] at r1
  rw [eb] at r2
  exact ⟨ea,eb,by omega,by omega⟩
end E6Su6Sp1InstantonComplex
