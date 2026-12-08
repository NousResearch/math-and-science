import Lemmas.AxisAction
import Lemmas.AxisGenerators
import Lemmas.TransportPullRank
import Lemmas.Hyperplane
namespace E6Su6Sp1InstantonComplex
private theorem cRank_scale {k} (S : Submodule ℂ (CF (k+1))) (z : CV) (c : ℂ) (hc : c ≠ 0) : cRank S (c • z) = cRank S z := by
  obtain ⟨T, hT⟩ := split_linear (k := k)
  unfold cRank
  rw [← hT, map_smul, hT, LinearMap.comp_smul, LinearMap.range_smul _ _ hc]
private theorem at_step {k} (S : Submodule ℂ (CF (k+1))) (q : Fin 3) (i : Fin 40) (hS : S.map (cpull (axisE q) (k+1)).toLinearMap = S) : Module.finrank ℂ (S.map (erase (axisPerm q i))) = Module.finrank ℂ (S.map (erase i)) := by
  have h := cpull_rank (axisE q) S (Pi.single (axisPerm q i) 1)
  rw [hS, axis_single, cRank_scale _ _ _ (axis_ne q i)] at h
  have h1 := hyperplane_rank S i
  have h2 := hyperplane_rank S (axisPerm q i)
  omega
private theorem base (q : Fin 3) : C2a.map (cpull (axisE q) 2).toLinearMap = C2a := by
  let e := cpull (axisE q) 2
  apply Submodule.eq_of_le_of_finrank_le
  · change (Submodule.span ℂ (Set.range splitForm)).map e.toLinearMap ≤ C2a
    rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩; exact axis_gen_mem q (axisE q) (axis_basis q) g
  · exact (Submodule.equivMapOfInjective e.toLinearMap e.injective C2a).finrank_eq.le

theorem axis_symmetry (i : Fin 40) : Module.finrank ℂ (C2a.map (erase i)) = Module.finrank ℂ (C2a.map (erase 0)) ∧ Module.finrank ℂ (C3a.map (erase i)) = Module.finrank ℂ (C3a.map (erase 0)) ∧ Module.finrank ℂ (C4a.map (erase i)) = Module.finrank ℂ (C4a.map (erase 0)) := by
  apply axis_orbit _ ⟨rfl,rfl,rfl⟩ _ i
  intro q j hj
  have h2 := base q
  have h3 : C3a.map (cpull (axisE q) 3).toLinearMap = C3a := by rw [C3a,cpull_succ,h2]
  have h4 : C4a.map (cpull (axisE q) 4).toLinearMap = C4a := by rw [C4a,cpull_succ,h3]
  exact ⟨(at_step C2a q j h2).trans hj.1, (at_step C3a q j h3).trans hj.2.1, (at_step C4a q j h4).trans hj.2.2⟩
end E6Su6Sp1InstantonComplex
