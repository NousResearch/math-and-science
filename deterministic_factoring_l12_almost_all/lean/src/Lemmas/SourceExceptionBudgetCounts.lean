import Lemmas.SearchSource
import Mathlib.NumberTheory.Harmonic.Bounds
open Real
namespace V7
/-- The nonprime prime powers embed into the image of base/exponent pairs. -/
theorem sourceExceptionBudgetCounts (X : ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ X ∧ ¬ n.Prime ∧ IsPrimePow n) : S.card ≤ X.sqrt*X.size := by
  classical
  let R := (Finset.Ioc 0 X.sqrt) ×ˢ (Finset.range X.size)
  have sub : S ⊆ R.image (fun z : ℕ × ℕ => z.1^z.2) := by
    intro n hn
    obtain ⟨hx,hc,h⟩ := hS n hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    have h2 : 2 ≤ k := by
      by_contra! hle
      have he : k=1 := by omega
      exact hc (by simpa [he] using hp)
    have hpX : p ≤ X.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using (Nat.pow_le_pow_right hp.pos h2).trans hx)
    have hkX : k < X.size := Nat.lt_size.mpr ((Nat.pow_le_pow_left hp.two_le k).trans hx)
    exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,hpX⟩,Finset.mem_range.mpr hkX⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [R]))
/-- Positive denominators only; valid for any subset, not just primes. -/
theorem exceptionHarmonic (X : ℕ) (P : Finset ℕ) (hP : P ⊆ Finset.Ioc 0 X) : ∑ p ∈ P, (p:ℝ)⁻¹ ≤ 1+log (X:ℝ) := by
  calc
    _ ≤ ∑ p ∈ Finset.Ioc 0 X, (p:ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hP (by intros;positivity)
    _ = (harmonic X : ℝ) := by
      rw [show Finset.Ioc 0 X = Finset.Ico 1 (X+1) by ext k;simp;omega,Finset.sum_Ico_eq_sum_range];simp [harmonic,add_comm]
    _ ≤ _ := harmonic_le_one_add_log X
end V7
