import Lemmas.CuspTransportT
import Mathlib.RingTheory.RootsOfUnity.Complex
namespace V7
open UpperHalfPlane
local notation "Q" => Function.Periodic.qParam 1
/-- Rotation and exceptional branch identities for the actual cusp parameters. -/
theorem cuspFourierBranchParameters (p : ℕ) (hp : 0 < p) (z : ℍ) : ∃ ζ t : ℂ,
    IsPrimitiveRoot ζ p ∧ t ≠ 0 ∧ t^p = Q z ∧
    (∀ i : Fin p, Q (cuspBranchH hp i.castSucc z) = ζ^i.val * t) ∧
    Q (cuspBranchH hp (Fin.last p) z) = (Q z)^p := by
  let u : ℂ := 2 * Real.pi * Complex.I
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨Complex.exp (u/p), Complex.exp (u*z/p), Complex.isPrimitiveRoot_exp p hp.ne', Complex.exp_ne_zero _, ?_, ?_, ?_⟩
  · simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ←Complex.exp_nat_mul]
    congr 1; dsimp [u]; field_simp
  · intro i
    rw [cuspBHCast, ←Complex.exp_nat_mul, ←Complex.exp_add]
    simp only [Function.Periodic.qParam,Complex.ofReal_one,div_one]
    congr 1; dsimp [u]; ring
  · rw [cuspBHLast]
    simp only [Function.Periodic.qParam,Complex.ofReal_one,div_one,←Complex.exp_nat_mul]
    congr 1; ring
end V7
