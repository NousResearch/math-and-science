import Lemmas.ThreeWeight
namespace E6Sp4InstantonComplex.ThreeRow
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem h0 : OK false 0 := by unfold OK; decide +kernel
private theorem h1 : OK false 1 := by unfold OK; decide +kernel
private theorem h2 : OK false 2 := by unfold OK; decide +kernel
private theorem h3 : OK false 3 := by unfold OK; decide +kernel
private theorem h4 : OK false 4 := by unfold OK; decide +kernel
private theorem h5 : OK false 5 := by unfold OK; decide +kernel
private theorem h6 : OK false 6 := by unfold OK; decide +kernel
private theorem h7 : OK false 7 := by unfold OK; decide +kernel
theorem full_checks (i : Fin 8) : OK false i := by
  fin_cases i
  exact h0
  exact h1
  exact h2
  exact h3
  exact h4
  exact h5
  exact h6
  exact h7
end E6Sp4InstantonComplex.ThreeRow
