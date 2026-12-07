import Lemmas.SWCombWitness
import Lemmas.SWPlainCycle
open SpectralWegner3Sqrt2
theorem swCapacity {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hk : 1 ≤ k) (r : ℝ) (hr : 2 ≤ r) (hs : SpectralRadiusLe G r) : swAdmits k r (swW k (swTier h)) := by
  have fold (l : List (ℕ × ℕ)) (w : ℕ) (hw : swAdmits k r w) (hc : ∀ e ∈ l, swAdmits k r (swPairCap k e.1 e.2)) : swAdmits k r (l.foldl (fun w e => max w (swPairCap k e.1 e.2)) w) := by
    induction l generalizing w with
    | nil => exact hw
    | cons a l ih =>
      apply ih
      · change swAdmits k r (max w (swPairCap k a.1 a.2))
        rcases le_total w (swPairCap k a.1 a.2) with h|h
        · rw [max_eq_right h]; exact hc _ (by simp)
        · rw [max_eq_left h]; exact hw
      · intro e he; exact hc e (by simp [he])
  exact fold _ _ (swPlainCycle k hk r hr) (fun e he => swCombWitness M hk r hs _ _ he)
