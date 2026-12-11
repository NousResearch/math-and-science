import Lemmas.Defs
import Lemmas.SchurIVT
import Lemmas.CubicRH
import Lemmas.Asymptotics

namespace NikolaevskiyInstability

/-- **Theorem 1 (Exact Infinite-Dimensional `3 × 3` Schur-Complement Reduction).** -/
theorem schur_complement_eigenvector
    {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]
    (Lcc : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Tail →ₗ[ℂ] (Fin 3 → ℂ))
    (C : (Fin 3 → ℂ) →ₗ[ℂ] Tail)
    (Ltt : Tail →ₗ[ℂ] Tail)
    (Λ : ℂ)
    (R : Tail →ₗ[ℂ] Tail)
    (hR : ∀ w : Tail, Ltt (R w) - Λ • R w = w)
    (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hS : ∀ v : Fin 3 → ℂ, S.mulVec v = Lcc.mulVec v - B (R (C v)))
    (hdet : (Λ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - S).det = 0) :
    ∃ (vc : Fin 3 → ℂ) (vt : Tail),
      vc ≠ 0 ∧
      Lcc.mulVec vc + B vt = Λ • vc ∧
      C vc + Ltt vt = Λ • vt :=
  Proofs.schur_complement_eigenvector_proof Lcc B C Ltt Λ R hR S hS hdet

/-- **Theorem 2 (1D Real IVT Instability Criterion for `3 × 3` Schur Complements).** -/
theorem real_ivt_instability
    (S : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x₀ : ℝ) (hx₀ : 0 ≤ x₀)
    (hcont : ∀ i j : Fin 3, ContinuousOn (fun t => S t i j) (Set.Ici x₀))
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ x₀, ∀ i j : Fin 3, |S t i j| ≤ M)
    (hneg : (x₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S x₀).det < 0) :
    ∃ Λ : ℝ, x₀ < Λ ∧ (Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S Λ).det = 0 :=
  Proofs.real_ivt_instability_proof S x₀ hx₀ hcont hbdd hneg

/-- **Theorem 3 (Quantitative Cubic Routh–Hurwitz Lower Bound).** -/
theorem cubic_routh_hurwitz_quantitative
    (c2 c1 c0 η : ℝ)
    (hc2 : 0 < c2)
    (hrh : 0 < c0 - c2 * c1)
    (hη_pos : 0 < η)
    (hη : 2 * η * ((c2 + 2 * η) ^ 2 + max c1 0) ≤ c0 - c2 * c1) :
    ∃ z₀ : ℂ, ∃ ρ : ℝ,
      realCubic c2 c1 c0 z₀ = 0 ∧
      η ≤ z₀.re ∧
      0 < ρ ∧
      ρ ≤ (2 : ℝ) / 3 * z₀.re ∧
      (∀ z : ℂ, ‖z - z₀‖ = ρ →
        z₀.re ^ 2 * max z₀.re (c2 / 3) / 18 ≤ ‖realCubic c2 c1 c0 z‖) ∧
      (0 ≤ c1 →
        ∀ z : ℂ, ‖z - z₀‖ = ρ →
          (8 : ℝ) / 9 * z₀.re * |z₀.im| * (c2 + 2 * z₀.re) ≤ ‖realCubic c2 c1 c0 z‖ ∧
          c1 + 2 * c2 * z₀.re + 3 * z₀.re ^ 2 ≤ z₀.im ^ 2) :=
  Proofs.cubic_routh_hurwitz_quantitative_proof c2 c1 c0 η hc2 hrh hη_pos hη

/-- **Theorem 4 (Minimum Modulus Principle Complex Instability Criterion).** -/
theorem minimum_modulus_zero_existence
    (h p₀ : ℂ → ℂ) (z₀ : ℂ) (ρ L : ℝ)
    (hρ : 0 < ρ)
    (hre : ρ < z₀.re)
    (hL : 0 < L)
    (hdiff : DifferentiableOn ℂ h (Metric.ball z₀ ρ))
    (hcont : ContinuousOn h (Metric.closedBall z₀ ρ))
    (hp0_zero : p₀ z₀ = 0)
    (hp0_bdry : ∀ z : ℂ, ‖z - z₀‖ = ρ → L ≤ ‖p₀ z‖)
    (hpert : ∀ z : ℂ, ‖z - z₀‖ ≤ ρ → 2 * ‖h z - p₀ z‖ < L) :
    ∃ Λ : ℂ, ‖Λ - z₀‖ ≤ ρ ∧ 0 < Λ.re ∧ h Λ = 0 :=
  Proofs.minimum_modulus_zero_existence_proof h p₀ z₀ ρ L hρ hre hL hdiff hcont hp0_zero hp0_bdry hpert

/-- **Theorem 5 (Uniform Tail Spectral Gap & Right Half-Plane Resolvent Bound).** -/
theorem nikolaevskiy_tail_spectral_gap :
    (∀ q δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 10 →
      ∀ n : ℤ, 2 ≤ |n| →
        (((1 : ℝ) ≤ q ∧ q ≤ (11 : ℝ) / 10) → (33 : ℝ) / 20 ≤ |((5 : ℝ) / 2 * δ + (q - 1)) + (n : ℝ) * q|) ∧
        (((9 : ℝ) / 10 ≤ q ∧ q ≤ (1 : ℝ)) → (33 : ℝ) / 20 ≤ |((2 : ℝ) / 5 * δ + (1 - q)) + (n : ℝ) * q|)) ∧
    (∀ κ r : ℝ, (33 : ℝ) / 20 ≤ |κ| → 0 ≤ r → r ≤ (1 : ℝ) / 4 →
      dispSymbol κ r ≤ -(739 : ℝ) / 100 ∧
      ∀ Λ : ℂ, 0 ≤ Λ.re →
        -dispSymbol κ r + Λ.re ≤ ‖((dispSymbol κ r : ℝ) : ℂ) - Λ‖) :=
  Proofs.tail_spectral_gap_proof

/-- **Theorem 6 (Exact Even/Odd Similarity Cancellation, Two-Scale Invariants, and Lemma 1.1 Contraction).** -/
theorem nikolaevskiy_asymptotic_invariants :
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
     Z2 * r1 ^ 2 - (1 - Zm) * r1 + CY * ((1 : ℝ) / 10) ^ 2 < 0) :=
  Proofs.asymptotic_invariants_proof

end NikolaevskiyInstability
