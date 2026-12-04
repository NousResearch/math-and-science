import Lemmas.ExceptionAssembly
namespace AlmostAllDetFactorL12
theorem main_theorem :
    DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine →
    ∀ A : ℝ, 0 < A → ∃ (M : MultiTapeTM) (C c : ℝ), 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, 4 ≤ N → ¬ Nat.Prime N → M.runsSafelyIn N (Nat.floor (C * L_subexp N (1 / 2) c))) ∧
      (∀ X : ℕ, 16 ≤ X → (M.exceptionCount C c X : ℝ) ≤ C * (X : ℝ) / L_subexp X (1 / 2) A) := by
  intro h _ A hA
  obtain ⟨D,K,hK,he⟩ := V7.sourceExceptions (V7.primeTent h) A hA
  obtain ⟨M,c,C₀,hc,hC₀,hr⟩ := uniformRun D
  let C := max K C₀
  have hKC : K ≤ C := le_max_left _ _
  have hC : C₀ ≤ C := le_max_right _ _
  refine ⟨M,C,c,hK.trans_le hKC,hc,?_,?_⟩
  · intro N hN _
    exact ⟨_,hr C hC N hN,V7.searchSafe D N⟩
  · intro X hX
    have hb := transferExceptions M C c D X (hr C hC) (V7.searchSafe D)
    calc
      (M.exceptionCount C c X : ℝ) ≤ ((V7.sourceFailures D X).card : ℝ) := by exact_mod_cast hb
      _ ≤ K*X/V7.scale X A := he X hX
      _ ≤ C*X/V7.scale X A := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (Nat.cast_nonneg X)) (Real.exp_nonneg _)
end AlmostAllDetFactorL12
