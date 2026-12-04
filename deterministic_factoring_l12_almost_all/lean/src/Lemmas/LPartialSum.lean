import Mathlib
open Finset Complex
namespace V7
theorem lPartialSum (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Icc 1 n, χ (k : ZMod q)‖ ≤ q := by
  let f (i : ℕ) := χ ((1+i : ℕ) : ZMod q)
  have block (a : ℕ) : ∑ i ∈ range q, f (a+i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (a+i))]
    have he (i : Fin q) : (ZMod.finEquiv q) i = (i.val : ZMod q) := by
      cases q with
      | zero => exact Fin.elim0 i
      | succ q => exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm)
    calc _ = ∑ i : ZMod q, χ ((1 + a : ZMod q) + i) := by
               apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv; intro i; simp [f, he, add_assoc]
         _ = ∑ i : ZMod q, χ i := by simpa [add_comm, Equiv.addRight] using Equiv.sum_comp (Equiv.addRight (1+a : ZMod q)) (fun x => χ x)
         _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have blocks (b : ℕ) : ∑ i ∈ range (q*b), f i = 0 := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, block, add_zero]
  have eq : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [eq, sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel]
  change ‖∑ i ∈ range n, f i‖ ≤ q
  conv_lhs => arg 1; lhs; rw [← Nat.div_add_mod n q]
  rw [sum_range_add, blocks, zero_add]
  calc _ ≤ ∑ _i ∈ range (n%q), (1:ℝ) := (norm_sum_le _ _).trans (sum_le_sum (fun i _ => χ.norm_le_one _))
       _ ≤ q := by simp; exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le
end V7
