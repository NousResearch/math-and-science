import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace NikolaevskiyInstability

/-- Linearized Nikolaevskiy dispersion symbol `g(κ, r) = κ^2 (r - (1 - κ^2)^2)`. -/
def dispSymbol (κ r : ℝ) : ℝ := κ ^ 2 * (r - (1 - κ ^ 2) ^ 2)

/-- Even/odd similarity matrix `P = [[1,0,1],[0,1,0],[1,0,-1]]` on `Fin 3`. -/
def evenOddP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; 0, 1, 0; 1, 0, -1]

/-- Inverse of `evenOddP`: `P⁻¹ = [[1/2,0,1/2],[0,1,0],[1/2,0,-1/2]]`. -/
noncomputable def evenOddPInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 : ℝ) / 2, 0, (1 : ℝ) / 2; 0, 1, 0; (1 : ℝ) / 2, 0, -(1 : ℝ) / 2]

/-- Five-mode algebraic model `3 × 3` Schur complement `S_model(q, δ, σ, a1)` at `r = (1 - q^2)^2 + δ^2`. -/
noncomputable def schurModel (q δ σ a1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := (1 - q ^ 2) ^ 2 + δ ^ 2
  let km2 := σ - 2 * q
  let km1 := σ - q
  let k0 := σ
  let kp1 := σ + q
  let kp2 := σ + 2 * q
  let a2 := -q * δ ^ 2
  !![dispSymbol km1 r + km1 * km2 * a1 ^ 2 / dispSymbol km2 r, km1 * a1, km1 * a2;
     -k0 * a1, dispSymbol k0 r, k0 * a1;
     -kp1 * a2, -kp1 * a1, dispSymbol kp1 r + kp1 * kp2 * a1 ^ 2 / dispSymbol kp2 r]

/-- Real cubic polynomial `z^3 + c2 z^2 + c1 z + c0` evaluated on `ℂ`. -/
def realCubic (c2 c1 c0 : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 + (c2 : ℂ) * z ^ 2 + (c1 : ℂ) * z + (c0 : ℂ)

/-- **Theorem 1 (Exact Infinite-Dimensional `3 × 3` Schur-Complement Reduction).**
For any complex vector space `Tail` and linear block operators `(Lcc, B, C, Ltt)`, if `R` is a
right inverse of `Ltt - Λ • id` and `det (Λ • 1 - (Lcc - B ∘ R ∘ C)) = 0`, then there exists
a nonzero coupled eigenvector `(v_crit, v_tail)` with `v_crit ≠ 0` solving the full system. -/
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
      C vc + Ltt vt = Λ • vt := by sorry

/-- **Theorem 2 (1D Real IVT Instability Criterion for `3 × 3` Schur Complements).**
If `S : ℝ → Matrix (Fin 3) (Fin 3) ℝ` is entrywise continuous and uniformly bounded on `[x₀, ∞)`
with `x₀ ≥ 0`, and `det (x₀ • 1 - S x₀) < 0`, then there exists a real `Λ > x₀` with
`det (Λ • 1 - S Λ) = 0`. -/
theorem real_ivt_instability
    (S : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x₀ : ℝ) (hx₀ : 0 ≤ x₀)
    (hcont : ∀ i j : Fin 3, ContinuousOn (fun t => S t i j) (Set.Ici x₀))
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ x₀, ∀ i j : Fin 3, |S t i j| ≤ M)
    (hneg : (x₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S x₀).det < 0) :
    ∃ Λ : ℝ, x₀ < Λ ∧ (Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S Λ).det = 0 := by sorry

/-- **Theorem 3 (Quantitative Cubic Routh–Hurwitz Lower Bound).**
For any monic real cubic `p(z) = z^3 + c2 z^2 + c1 z + c0` with `c2 > 0` and `c0 - c2 c1 > 0`,
every `η > 0` satisfying `2 η ((c2 + 2 η)^2 + max c1 0) ≤ c0 - c2 c1` certifies a root `z₀ ∈ ℂ`
with `Re(z₀) ≥ η` and a circle radius `ρ ∈ (0, (2/3) Re(z₀)]` strictly inside `{Re(z) > 0}`
on which `|p(z)| ≥ Re(z₀)^2 * max (Re(z₀)) (c2 / 3) / 18` (and whenever `0 ≤ c1`,
`|p(z)| ≥ (8/9) Re(z₀) |Im(z₀)| (c2 + 2 Re(z₀))` with `Im(z₀)^2 ≥ c1 + 2 c2 Re(z₀) + 3 Re(z₀)^2`). -/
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
          c1 + 2 * c2 * z₀.re + 3 * z₀.re ^ 2 ≤ z₀.im ^ 2) := by sorry

/-- **Theorem 4 (Minimum Modulus Principle Complex Instability Criterion).**
If `h : ℂ → ℂ` is holomorphic on `ball z₀ ρ` and continuous on `closedBall z₀ ρ` inside `{Re(z) > 0}`
(`0 < ρ < Re(z₀)`), `p₀ z₀ = 0`, `L ≤ ‖p₀ z‖` on `‖z - z₀‖ = ρ`, and `2 * ‖h z - p₀ z‖ < L` on
`‖z - z₀‖ ≤ ρ`, then `h` has a zero `Λ` in the closed disk with `Re(Λ) > 0`. -/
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
    ∃ Λ : ℂ, ‖Λ - z₀‖ ≤ ρ ∧ 0 < Λ.re ∧ h Λ = 0 := by sorry

/-- **Theorem 5 (Uniform Tail Spectral Gap & Right Half-Plane Resolvent Bound).**
On both onset branches (`q ∈ [1, 11/10], σ = (5/2) δ + (q - 1)` and `q ∈ [9/10, 1], σ = (2/5) δ + (1 - q)`,
with `0 < δ ≤ 1/10`), every tail Bloch mode `|n| ≥ 2` satisfies `|σ + n q| ≥ 33/20`, and for all
`|κ| ≥ 33/20` and `r ∈ [0, 1/4]`:
  `dispSymbol κ r ≤ -739/100 < 0` and `∀ Λ : ℂ, 0 ≤ Λ.re → -dispSymbol κ r + Λ.re ≤ ‖(dispSymbol κ r : ℂ) - Λ‖`. -/
theorem nikolaevskiy_tail_spectral_gap :
    (∀ q δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 10 →
      ∀ n : ℤ, 2 ≤ |n| →
        (((1 : ℝ) ≤ q ∧ q ≤ (11 : ℝ) / 10) → (33 : ℝ) / 20 ≤ |((5 : ℝ) / 2 * δ + (q - 1)) + (n : ℝ) * q|) ∧
        (((9 : ℝ) / 10 ≤ q ∧ q ≤ (1 : ℝ)) → (33 : ℝ) / 20 ≤ |((2 : ℝ) / 5 * δ + (1 - q)) + (n : ℝ) * q|)) ∧
    (∀ κ r : ℝ, (33 : ℝ) / 20 ≤ |κ| → 0 ≤ r → r ≤ (1 : ℝ) / 4 →
      dispSymbol κ r ≤ -(739 : ℝ) / 100 ∧
      ∀ Λ : ℂ, 0 ≤ Λ.re →
        -dispSymbol κ r + Λ.re ≤ ‖((dispSymbol κ r : ℝ) : ℂ) - Λ‖) := by sorry

/-- **Theorem 6 (Exact Even/Odd Similarity Cancellation, Two-Scale Invariants, and Lemma 1.1 Contraction).**
(a) `evenOddPInv * evenOddP = 1` and `(evenOddPInv * schurModel q δ σ a1 * evenOddP) 1 0 = 0` identically.
(b) Right half (`δ > 0, ε ≥ 0, σ = (5/2) δ + ε`): leading Schur determinant `≥ 48 (δ^2 + ε^2)^3 > 0`
    and super-leading resonance `576 δ^2 ε σ^2 ≥ 0`.
(c) Critical onset `q = 1` (`δ > 0, σ = (2/5) δ`): `c2 > 0`, `c1 > 0`, and `c0 - c2 c1 > 22 δ^6 > 0`.
(d) Lemma 1.1 exact rational Radii-Polynomial inequalities on `0 < δ ≤ 1/10`:
    with `C_Y = 76/1000`, `Z_max = 354/1000`, `Z_2 = 157/100`, `C_r = 3/25`, `r_1 = 2/5`,
    we have `Z_max < 1`, `P(C_r δ^2) < 0` for all `0 < δ ≤ 1/10`, and `P(r_1) < 0` at `δ = 1/10`. -/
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
     Z2 * r1 ^ 2 - (1 - Zm) * r1 + CY * ((1 : ℝ) / 10) ^ 2 < 0) := by sorry

end NikolaevskiyInstability
