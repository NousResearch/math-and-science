import Lemmas.UniversalCriterion
import Lemmas.BDIPivotFamily
import Lemmas.AIII2Witnesses
import Lemmas.AIII3Witnesses
import Lemmas.CIICanonicalExactness
import Lemmas.PrimitiveCollapse

namespace CartanClassicalInstantonSymbols

theorem universal_Q1_criterion {ι : Type*} [Fintype ι] (K : Submodule ℝ (Alt ι 2)) :
    (∀ ξ : ι → ℝ, ξ ≠ 0 → ExactAt1 K ξ) ↔
      ∀ ξ η : ι → ℝ, wedge1 ξ (covec η) ∈ K → wedge1 ξ (covec η) = 0 :=
  universalFromMinors K

theorem bdi_2q_obstruction (q : ℕ) (hq : 3 ≤ q) (ξ : Fin 2 × Fin q → ℝ) (hξ : ξ ≠ 0) :
    HasIndepH2Cocycles (K_BDI2 q) ξ (Nat.choose (q + 1) 2 - 2) :=
  bdiFromRank q hq ξ hξ

theorem aiii_p2_p3_obstruction (q : ℕ) (hq : 3 ≤ q) :
    (∃ ξ : Fin 2 × Fin q × Fin 2 → ℝ, ξ ≠ 0 ∧ HasIndepH2Cocycles (K_AIII 2 q) ξ 2) ∧
    (∃ ξ : Fin 3 × Fin q × Fin 2 → ℝ, ξ ≠ 0 ∧ HasIndepH3Cocycles (K_AIII 3 q) ξ 5) :=
  ⟨aiiiTwo q hq, aiiiThree q hq⟩

theorem cii_1q_complete_classification :
    I3 (K_CII1 2) = ⊤ ∧
    I4 (K_CII1 3) = ⊤ ∧
    (∀ ξ : Fin 3 × Fin 4 → ℝ, ξ ≠ 0 → ExactAt1 (K_CII1 3) ξ ∧ ExactAt2 (K_CII1 3) ξ) ∧
    (∀ q : ℕ, 4 ≤ q → ∀ ξ : Fin q × Fin 4 → ℝ, ξ ≠ 0 →
      ExactAt1 (K_CII1 q) ξ ∧ ExactAt2 (K_CII1 q) ξ ∧ ExactAt3 (K_CII1 q) ξ) := by
  obtain ⟨h₂, h₃⟩ := cii_degree_collapse
  refine ⟨h₂, h₃, ?_, ?_⟩
  · intro ξ hξ
    have h := cii_transport 3 0 ξ hξ (cii_canonical 3 0)
    exact ⟨h.1 (by decide), h.2.1 (by decide)⟩
  · intro q hq ξ hξ
    let j : Fin q := ⟨0, by omega⟩
    have h := cii_transport q j ξ hξ (cii_canonical q j)
    exact ⟨h.1 (by omega), h.2.1 (by omega), h.2.2 (by omega)⟩

end CartanClassicalInstantonSymbols
