import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace MSRDFullBlocksDim4

/-- Intersection of an `F`-subspace `U ⊆ K^4` with the `K`-hyperplane `v^⊥`. -/
def hyperplaneInter {F K : Type*} [Field F] [Field K] [Algebra F K]
    (U : Submodule F (Fin 4 → K)) (v : Fin 4 → K) : Submodule F (Fin 4 → K) where
  carrier := {u | u ∈ U ∧ dotProduct v u = 0}
  add_mem' {x y} hx hy := ⟨U.add_mem hx.1 hy.1, by simp [dotProduct_add, hx.2, hy.2]⟩
  zero_mem' := ⟨U.zero_mem, by simp⟩
  smul_mem' c {x} hx := ⟨U.smul_mem c hx.1, by
    rw [dotProduct_smul, hx.2, smul_zero]⟩

/-- Open Conjecture 6.21 (MSRD Conjecture, full-block case `k = 4, m = 2`, Remark 6.22(b)) of
    Valentina Astore and Ferdinando Zullo ("On the Length of Maximum Sum-Rank Distance Codes",
    arXiv:2610.23633, Oct 16, 2026):
    For any finite field `F` of order `q` and quadratic extension `K / F` (`[K : F] = 2`),
    any `[(2, ..., 2), 4]_{q²/q}` MSRD system of `t ≥ 4` blocks of `F`-dimension `2` in `K^4`
    must satisfy `t ≤ q - 1`. (For `q = 4`, `t = 4` already tests the conjecture!) -/
theorem msrd_full_blocks_dim4_m2 :
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K],
      Module.finrank F K = 2 →
      ∀ (t : ℕ), 4 ≤ t →
      ∀ (U : Fin t → Submodule F (Fin 4 → K)),
        (∀ i, Module.finrank F (U i) = 2) →
        (∀ v : Fin 4 → K, v ≠ 0 →
          (∑ i : Fin t, Module.finrank F (hyperplaneInter (U i) v)) ≤ 3) →
        t ≤ Fintype.card F - 1 := by
  sorry

end MSRDFullBlocksDim4
