import Lemmas.Model
namespace E8E7Sp1InstantonComplex
theorem forward_exact (hd : RealDims) (hb : RealBounds) (hc : ComplexInclusions) (ht : ∀ k, Module.finrank ℝ (Form k) = Nat.choose 112 k) : ForwardExact := by
  intro x hx
  obtain ⟨_,_,hq2,_,_,hq3⟩ := hd
  obtain ⟨b0,b1,b2,b3⟩ := hb x hx
  obtain ⟨i0,i1,i2⟩ := hc x
  have t0 : Module.finrank ℝ (Form 0) = 1 := by simpa only [Nat.choose_zero_right] using ht 0
  have t1 : Module.finrank ℝ (Form 1) = 112 := by simpa only [Nat.choose_one_right] using ht 1
  have n0 := LinearMap.finrank_range_add_finrank_ker (d0 x)
  have n1 := LinearMap.finrank_range_add_finrank_ker (d1 x)
  have n2 := LinearMap.finrank_range_add_finrank_ker (d2 x)
  have n3 := LinearMap.finrank_range_add_finrank_ker (d3 x)
  exact ⟨Submodule.finrank_eq_zero.mp (by omega), (Submodule.eq_of_le_of_finrank_le i0 (by omega)).symm, (Submodule.eq_of_le_of_finrank_le i1 (by omega)).symm, (Submodule.eq_of_le_of_finrank_le i2 (by omega)).symm⟩
end E8E7Sp1InstantonComplex
