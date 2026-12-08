import Lemmas.LowerExact
import Lemmas.QuarticOrbitFactorization
namespace E7Spin12Sp1InstantonComplex
/-- Only the loss of quartic rank on deletion is needed for exactness. -/
theorem split_bounds_of_drop (hdrop : orbitTotal false ≤ orbitTotal true + 4283) (z : Fin 64 → ℂ) (hz : z ≠ 0) : 63 ≤ cRank C2a z ∧ 1884 ≤ cRank C3a z ∧ 35428 ≤ cRank C4a z := by
  obtain ⟨b1,b2⟩ := lower_bounds z hz
  refine ⟨b1,b2,lowest_weight C4a split_grading.1 split_grading.2.2.2 ?_ z hz⟩
  intro i
  have h := hyperplane_rank C4a i
  rw [(axis_symmetry i).2.2] at h
  have hf : Module.finrank ℂ C4a = orbitTotal false := quartic_orbits false
  have hd : Module.finrank ℂ (C4a.map (erase 0)) = orbitTotal true := quartic_orbits true
  rw [hf,hd] at h; norm_num [Nat.choose] at h; omega
theorem forward_of_drop (hdrop : orbitTotal false ≤ orbitTotal true + 4283) : Forward := by
  intro x hx
  obtain ⟨z,hz,_,_,h3⟩ := split_transport x hx
  have b3 := (split_bounds_of_drop hdrop z hz).2.2
  obtain ⟨ea,eb,_,r2⟩ := exact_through_two x hx
  obtain ⟨_,_,_,_,_,n3⟩ := numeric_dims
  have r3 := (d3 x).finrank_range_add_finrank_ker
  exact ⟨d0_injective x hx,ea,eb,(Submodule.eq_of_le_of_finrank_le (chain_zero x).2.2 (by omega)).symm⟩
end E7Spin12Sp1InstantonComplex
