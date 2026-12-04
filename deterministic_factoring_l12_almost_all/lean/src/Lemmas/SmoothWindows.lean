import Lemmas.WindowScalarWitness
namespace V7
noncomputable section
def window (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2*p+2)).filter (fun h => h%4 = 2 ∧ p+1 ≠ h ∧ |(p:ℝ)+1-h| < Real.sqrt p ∧ ∀ r : ℕ, r.Prime → r ∣ h → (r:ℝ) ≤ scale p 2)
def good (p : ℕ) : Prop := Real.sqrt p / scale p 2 ≤ ((window p).card : ℝ)
def badPrimes (P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc P (2*P)).filter (fun p => p.Prime ∧ ¬ good p)
theorem smoothWindows : Spectral → ∃ P₀ : ℕ, ∀ P ≥ P₀, ((badPrimes P).card:ℝ) ≤ (P:ℝ)^(2/3:ℝ) := by
  classical
  intro hs
  obtain ⟨K,hK,H⟩ := windowQuantitative hs
  obtain ⟨P₀,h₀⟩ := windowScalarWitness K hK
  refine ⟨max 100 P₀,fun P hP => ?_⟩
  obtain ⟨n,Y,R,T,a,h⟩ := h₀ P (le_trans (le_max_right _ _) hP)
  apply H (le_trans (le_max_left _ _) hP) h (badPrimes P)
  intro p hp
  have h' := Finset.mem_filter.mp (show p∈(Finset.Icc P (2*P)).filter _ from hp)
  exact ⟨(Finset.mem_Icc.mp h'.1).1,(Finset.mem_Icc.mp h'.1).2,lt_of_not_ge h'.2.2⟩
end
end V7
