import Lemmas.AxisAction
import Lemmas.AxisBase
namespace E7Su8InstantonComplex
theorem axis_symmetry (i : Fin 70) : Module.finrank ℂ (C2a.map (erase i)) = Module.finrank ℂ (C2a.map (erase 0)) ∧ Module.finrank ℂ (C3a.map (erase i)) = Module.finrank ℂ (C3a.map (erase 0)) ∧ Module.finrank ℂ (C4a.map (erase i)) = Module.finrank ℂ (C4a.map (erase 0)) := by
  apply AxisOrbit _ ⟨rfl,rfl,rfl⟩ _ i
  intro q j hj
  have h2 := AxisBase q (AxisAction q)
  have h3 : C3a.map (AxisPull (AxisLin q) 3).toLinearMap = C3a := by rw [C3a,AxisPullSucc,h2]
  have h4 : C4a.map (AxisPull (AxisLin q) 4).toLinearMap = C4a := by rw [C4a,AxisPullSucc,h3]
  have step {k : ℕ} (S : Submodule ℂ (CF k)) (hs : S.map (AxisPull (AxisLin q) k).toLinearMap = S) := AxisErasedRank _ (AxisMoveInj q) (fun l => (AxisSign q l:ℂ)) _ (AxisLinCb q) j S hs
  exact ⟨(step C2a h2).trans hj.1,(step C3a h3).trans hj.2.1,(step C4a h4).trans hj.2.2⟩
end E7Su8InstantonComplex
