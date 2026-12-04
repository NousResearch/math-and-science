import Mathlib
namespace V7
open Polynomial
theorem quarticFib {F : Type*} [Field F] [Fintype F] [DecidableEq F] (s a z : F) (hs : s ≠ 0) : (Finset.univ.filter (fun x : F => (s*x^2)^2+a*(s*x^2)=z)).card ≤ 4 := by
  let P : Polynomial F := C (s^2)*X^4+C (a*s)*X^2-C z
  have htop : (C (s^2)*X^4).natDegree = 4 := by rw [natDegree_C_mul (pow_ne_zero _ hs), natDegree_X_pow]
  have hlow : (C (a*s)*X^2).natDegree ≤ 2 := by
    by_cases h : a*s=0
    · simp [h]
    · rw [natDegree_C_mul h, natDegree_X_pow]
  have hdeg : P.natDegree = 4 := by
    dsimp [P]; rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt (by omega : (C (a*s)*X^2).natDegree < (C (s^2)*X^4).natDegree), htop]
  have hP : P ≠ 0 := by intro e; simp [e] at hdeg
  rw [← hdeg]
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots hP).mpr
  have h := (Finset.mem_filter.mp (show x ∈ Finset.univ.filter (fun x : F => (s*x^2)^2+a*(s*x^2)=z) from hx)).2
  simp only [IsRoot, P, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination h
end V7
