import Lemmas.SLSearch
namespace V7.SL.Ctrl
/-- The initialized controller returns the locked search value when the trial implements GuardNat.run. -/
theorem searchCorrect (D : ℕ) (v : Mem) (trial : Prog) (ok : TrialOK (v 0) trial (GuardNat.run (v 0))) (hN : 1 < v 0) (hU : v 1 = V7.cutoff D (v 0)) (hn : v 2 = (v 0).size) (hr : v 64 = (v 0).sqrt) (hH : v 65 = (v 2)^6) : (searchProg trial).eval v 0 = V7.search D (v 0) := by
  rw [firstWithCorrect v trial _ ok hH, ← GuardNat.searchEq hN D]
  simp [GuardNat.first, GuardNat.natCut, V7.cutoff, hU, hn, hr]
end V7.SL.Ctrl
