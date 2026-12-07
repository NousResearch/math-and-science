import Lemmas.SWShapeCycleCopy
import Lemmas.SWShapeCycleRadius
import Lemmas.SWShapeChordless
import Lemmas.SWShapeLayout
import Lemmas.SWShapeLayoutMetric

theorem swCyclicShape {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) (hc : G.Connected) (ha : ¬ G.IsAcyclic) (hr : r ≤ 3/Real.sqrt 2) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G r) : 2 ≤ r ∧ ∃ (L : ℕ) (h : Fin L → ℕ), Nonempty (SWModel G L h) := by
  obtain ⟨L,hL,⟨c⟩⟩ := swShapeCycleCopy G ha
  have hcap : SpectralWegner3Sqrt2.SpectralRadiusLe G (3 / Real.sqrt 2) := fun x => (hs x).trans (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨h,e,he⟩ := swShapeLayout G hL c (swShapeChordless G hL c hcap) hc hcap
  exact ⟨swShapeCycleRadius G hL c r hs,L,h,swShapeLayoutMetric hL hc e he⟩
