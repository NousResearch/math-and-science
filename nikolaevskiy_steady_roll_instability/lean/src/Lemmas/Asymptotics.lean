import Lemmas.Defs
import Mathlib.Tactic

namespace NikolaevskiyInstability.Proofs

open NikolaevskiyInstability

lemma tail_spectral_gap_proof :
    (∀ q δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 10 →
      ∀ n : ℤ, 2 ≤ |n| →
        (((1 : ℝ) ≤ q ∧ q ≤ (11 : ℝ) / 10) → (33 : ℝ) / 20 ≤ |((5 : ℝ) / 2 * δ + (q - 1)) + (n : ℝ) * q|) ∧
        (((9 : ℝ) / 10 ≤ q ∧ q ≤ (1 : ℝ)) → (33 : ℝ) / 20 ≤ |((2 : ℝ) / 5 * δ + (1 - q)) + (n : ℝ) * q|)) ∧
    (∀ κ r : ℝ, (33 : ℝ) / 20 ≤ |κ| → 0 ≤ r → r ≤ (1 : ℝ) / 4 →
      dispSymbol κ r ≤ -(739 : ℝ) / 100 ∧
      ∀ Λ : ℂ, 0 ≤ Λ.re →
        -dispSymbol κ r + Λ.re ≤ ‖((dispSymbol κ r : ℝ) : ℂ) - Λ‖) := by
  constructor
  · intro q δ hδ0 hδ1 n hn
    have hn_r : (2 : ℝ) ≤ |(n : ℝ)| := by
      have : (2 : ℤ) ≤ |n| := hn
      exact_mod_cast this
    have hn_cases : (2 : ℝ) ≤ (n : ℝ) ∨ (n : ℝ) ≤ -2 := by
      rcases le_or_gt 0 (n : ℝ) with h | h
      · left; rwa [abs_of_nonneg h] at hn_r
      · right; rw [abs_of_neg h] at hn_r; linarith
    constructor
    · rintro ⟨hq1, hq2⟩
      rcases hn_cases with h | h
      · have hpos : (33 : ℝ) / 20 ≤ (5 : ℝ) / 2 * δ + (q - 1) + (n : ℝ) * q := by nlinarith
        exact hpos.trans (le_abs_self _)
      · have hneg : (33 : ℝ) / 20 ≤ -(((5 : ℝ) / 2 * δ + (q - 1)) + (n : ℝ) * q) := by nlinarith
        exact hneg.trans (neg_le_abs _)
    · rintro ⟨hq1, hq2⟩
      rcases hn_cases with h | h
      · have hpos : (33 : ℝ) / 20 ≤ (2 : ℝ) / 5 * δ + (1 - q) + (n : ℝ) * q := by nlinarith
        exact hpos.trans (le_abs_self _)
      · have hneg : (33 : ℝ) / 20 ≤ -(((2 : ℝ) / 5 * δ + (1 - q)) + (n : ℝ) * q) := by nlinarith
        exact hneg.trans (neg_le_abs _)
  · intro κ r hκ hr0 hr1
    have hκ2 : ((33 : ℝ) / 20) ^ 2 ≤ κ ^ 2 := by
      rw [← sq_abs κ]
      nlinarith [abs_nonneg κ]
    have hdisp : dispSymbol κ r ≤ -(739 : ℝ) / 100 := by
      unfold dispSymbol
      have h1 : (1 - κ ^ 2) ^ 2 ≥ (((33 : ℝ) / 20) ^ 2 - 1) ^ 2 := by nlinarith
      have h2 : r - (1 - κ ^ 2) ^ 2 ≤ (1 : ℝ) / 4 - (((33 : ℝ) / 20) ^ 2 - 1) ^ 2 := by linarith
      nlinarith
    refine ⟨hdisp, fun Λ hΛ => ?_⟩
    have hre : -dispSymbol κ r + Λ.re = ((Λ - ((dispSymbol κ r : ℝ) : ℂ))).re := by simp; ring
    have hle : ((Λ - ((dispSymbol κ r : ℝ) : ℂ))).re ≤ ‖Λ - ((dispSymbol κ r : ℝ) : ℂ)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hnorm : ‖Λ - ((dispSymbol κ r : ℝ) : ℂ)‖ = ‖((dispSymbol κ r : ℝ) : ℂ) - Λ‖ := norm_sub_rev _ _
    linarith

lemma asymptotic_invariants_proof :
    evenOddPInv * evenOddP = 1 ∧
    (∀ q δ σ a1 : ℝ, (evenOddPInv * schurModel q δ σ a1 * evenOddP) 1 0 = 0) ∧
    (∀ δ ε : ℝ, 0 < δ → 0 ≤ ε →
      let σ := (5 : ℝ) / 2 * δ + ε
      48 * (δ ^ 2 + ε ^ 2) ^ 3 ≤
        -8 * σ ^ 2 * (66 * δ ^ 4 - 852 * δ ^ 2 * ε ^ 2 - 71 * δ ^ 2 * σ ^ 2 - 8 * ε ^ 2 * σ ^ 2 + 2 * σ ^ 4) ∧
      0 ≤ 576 * δ ^ 2 * ε * σ ^ 2) ∧
    (∀ δ : ℝ, 0 < δ →
      let σ := (2 : ℝ) / 5 * δ
      let c2 := 2 * δ ^ 2 + 9 * σ ^ 2
      let c1 := 2 * σ ^ 2 * (41 * δ ^ 2 + 12 * σ ^ 2)
      let c0 := 8 * σ ^ 2 * (66 * δ ^ 4 - 71 * δ ^ 2 * σ ^ 2 + 2 * σ ^ 4)
      0 < c2 ∧ 0 < c1 ∧ (22 : ℝ) * δ ^ 6 < c0 - c2 * c1) ∧
    (let CY : ℝ := 76 / 1000
     let Zm : ℝ := 354 / 1000
     let Z2 : ℝ := 157 / 100
     let Cr : ℝ := 3 / 25
     let r1 : ℝ := 2 / 5
     Zm < 1 ∧
     (∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 10 →
       Z2 * (Cr * δ ^ 2) ^ 2 - (1 - Zm) * (Cr * δ ^ 2) + CY * δ ^ 2 < 0) ∧
     Z2 * r1 ^ 2 - (1 - Zm) * r1 + CY * ((1 : ℝ) / 10) ^ 2 < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [evenOddPInv, evenOddP, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · intro q δ σ a1
    simp [evenOddPInv, evenOddP, schurModel, Matrix.mul_apply, Fin.sum_univ_three]
  · intro δ ε hδ hε
    dsimp only
    constructor
    · have hdiff :
          -8 * ((5 : ℝ) / 2 * δ + ε) ^ 2 *
            (66 * δ ^ 4 - 852 * δ ^ 2 * ε ^ 2 - 71 * δ ^ 2 * ((5 : ℝ) / 2 * δ + ε) ^ 2 -
              8 * ε ^ 2 * ((5 : ℝ) / 2 * δ + ε) ^ 2 + 2 * ((5 : ℝ) / 2 * δ + ε) ^ 4) -
          48 * (δ ^ 2 + ε ^ 2) ^ 3 =
          (59733 : ℝ) / 4 * δ ^ 6 + 23485 * δ ^ 5 * ε + 56353 * δ ^ 4 * ε ^ 2 +
            38760 * δ ^ 3 * ε ^ 3 + 8140 * δ ^ 2 * ε ^ 4 + 400 * δ * ε ^ 5 := by ring
      have hpos : (0 : ℝ) ≤ (59733 : ℝ) / 4 * δ ^ 6 + 23485 * δ ^ 5 * ε +
          56353 * δ ^ 4 * ε ^ 2 + 38760 * δ ^ 3 * ε ^ 3 + 8140 * δ ^ 2 * ε ^ 4 + 400 * δ * ε ^ 5 := by
        positivity
      linarith
    · positivity
  · intro δ hδ
    dsimp only
    refine ⟨by positivity, by positivity, ?_⟩
    have hδ6 : (0 : ℝ) < δ ^ 6 := by positivity
    have hcalc :
        8 * ((2 : ℝ) / 5 * δ) ^ 2 * (66 * δ ^ 4 - 71 * δ ^ 2 * ((2 : ℝ) / 5 * δ) ^ 2 + 2 * ((2 : ℝ) / 5 * δ) ^ 4) -
        (2 * δ ^ 2 + 9 * ((2 : ℝ) / 5 * δ) ^ 2) * (2 * ((2 : ℝ) / 5 * δ) ^ 2 * (41 * δ ^ 2 + 12 * ((2 : ℝ) / 5 * δ) ^ 2)) -
        22 * δ ^ 6 = (474 : ℝ) / 625 * δ ^ 6 := by ring
    linarith
  · dsimp only
    refine ⟨by norm_num, ?_, by norm_num⟩
    intro δ hδ0 hδ1
    have hδ2_pos : 0 < δ ^ 2 := by positivity
    have hδ2_le : δ ^ 2 ≤ (1 : ℝ) / 100 := by nlinarith
    have hfac :
        (157 : ℝ) / 100 * ((3 : ℝ) / 25 * δ ^ 2) ^ 2 - (1 - 354 / 1000) * ((3 : ℝ) / 25 * δ ^ 2) +
          76 / 1000 * δ ^ 2 =
        δ ^ 2 * ((157 : ℝ) / 100 * ((3 : ℝ) / 25) ^ 2 * δ ^ 2 - 152 / 100000) := by ring
    have hneg : (157 : ℝ) / 100 * ((3 : ℝ) / 25) ^ 2 * δ ^ 2 - 152 / 100000 < 0 := by nlinarith
    rw [hfac]
    exact mul_neg_of_pos_of_neg hδ2_pos hneg

end NikolaevskiyInstability.Proofs
