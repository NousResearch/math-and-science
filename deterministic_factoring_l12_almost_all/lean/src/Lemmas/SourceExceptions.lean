import Lemmas.SourceExceptionBudgetFinish
import Lemmas.MarkedFibers
namespace V7
noncomputable def sourceFailures (D X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (X/2) X).filter (fun N => 4 ≤ N ∧ ¬ N.Prime ∧ search D N = 0)
theorem sourceExceptions (hs : Spectral) (A : ℝ) (hA : 0 < A) : ∃ (D : ℕ) (K : ℝ), 0 < K ∧ ∀ X : ℕ, 16 ≤ X → ((sourceFailures D X).card : ℝ) ≤ K * X / scale X A := by
  classical
  obtain ⟨p₀,hm⟩ := markedFibers hs
  obtain ⟨D,K,hK,H⟩ := sourceExceptionBudgetFinish hs A hA.le p₀ hm
  refine ⟨D,K,hK,fun X hX => H X (sourceFailures D X) hX ?_⟩
  intro N hN
  obtain ⟨hI,_,hn,hf⟩ := Finset.mem_filter.mp (show N ∈ (Finset.Ico (X/2) X).filter _ from hN)
  exact ⟨(Finset.mem_Ico.mp hI).1,(Finset.mem_Ico.mp hI).2.le,hn,hf⟩
end V7
