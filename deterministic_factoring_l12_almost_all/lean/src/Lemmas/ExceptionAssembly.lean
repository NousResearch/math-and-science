import Lemmas.UniformRun
import Lemmas.SourceExceptions

theorem AlmostAllDetFactorL12.transferExceptions (M : AlmostAllDetFactorL12.MultiTapeTM) (C c : ℝ) (D X : ℕ) (h : ∀ N : ℕ, 4 ≤ N → M.outputsIn N (V7.search D N) (Nat.floor (C*V7.scale N c))) (hs : ∀ N, V7.search D N = 0 ∨ V7.proper N (V7.search D N)) : M.exceptionCount C c X ≤ (V7.sourceFailures D X).card := by
  classical
  unfold MultiTapeTM.exceptionCount V7.sourceFailures
  apply Finset.card_le_card
  intro N hN
  simp only [Finset.mem_filter] at hN ⊢
  obtain ⟨hI, h4, hc, hfail⟩ := hN
  refine ⟨hI, h4, hc, ?_⟩
  rcases hs N with hzero | hp
  · exact hzero
  · exact (hfail ⟨V7.search D N, h N h4, hp⟩).elim
