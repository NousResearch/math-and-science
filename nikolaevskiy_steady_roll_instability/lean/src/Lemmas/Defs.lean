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

end NikolaevskiyInstability
