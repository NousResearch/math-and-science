import Lemmas.LowerExact
import Lemmas.QcFinal
namespace E7Su8InstantonComplex
theorem split_bounds_of_drop (h : qcOrbitTotal false ≤ qcOrbitTotal true + 4277) (z : Fin 70 → ℂ) (hz : z ≠ 0) : 69 ≤ cRank C2a z ∧ 2283 ≤ cRank C3a z ∧ 48117 ≤ cRank C4a z := by
  obtain ⟨b1,b2⟩ := lower_bounds z hz
  refine ⟨b1,b2,lowest_weight C4a split_grading.1 split_grading.2.2.2 ?_ z hz⟩
  intro i
  have t := hyperplane_rank C4a i
  rw [(axis_symmetry i).2.2] at t
  have hf : Module.finrank ℂ C4a = qcOrbitTotal false := qc_rank_orbits false
  have hd : Module.finrank ℂ (C4a.map (erase 0)) = qcOrbitTotal true := qc_rank_orbits true
  rw [hf,hd] at t
  have hc : Nat.choose 69 3 = 52394 := by decide
  rw [hc] at t; omega
theorem forward_of_drop (h : qcOrbitTotal false ≤ qcOrbitTotal true + 4277) : Forward := by
  intro x hx
  obtain ⟨z,hz,_,_,h3⟩ := split_transport x hx
  have b3 := (split_bounds_of_drop h z hz).2.2
  obtain ⟨ea,eb,_,r2⟩ := exact_through_two x hx
  have n3 := numeric_dims.2.2.2
  have r3 := (d3 x).finrank_range_add_finrank_ker
  exact ⟨d0_injective x hx,ea,eb,(Submodule.eq_of_le_of_finrank_le (chain_zero x).2.2 (by omega)).symm⟩
end E7Su8InstantonComplex
