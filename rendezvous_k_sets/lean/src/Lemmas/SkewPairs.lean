import Mathlib

namespace RendezvousKSets
open Polynomial

private noncomputable def rootP {n : ℕ} (s : Finset (Fin n)) : Polynomial ℚ :=
  ∏ z ∈ s, (X - C (z.val : ℚ))

private theorem rootP_deg {n : ℕ} (s : Finset (Fin n)) : (rootP s).natDegree ≤ s.card := by
  have h := natDegree_prod_le s (fun z : Fin n => X - C (z.val : ℚ))
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

private theorem rootP_zero {n : ℕ} (s : Finset (Fin n)) (x : Fin n) :
    (rootP s).eval (x.val : ℚ) = 0 ↔ x ∈ s := by
  classical
  simp [rootP, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, ← Fin.ext_iff]

/-- Coefficients of `p(X)p(Y)` on unordered exponent pairs. -/
private noncomputable def coeffV (b : ℕ) (p : Polynomial ℚ) : Sym2 (Fin (b+1)) → ℚ :=
  Sym2.lift ⟨fun u v => p.coeff u.val * p.coeff v.val, fun _ _ => mul_comm _ _⟩

private noncomputable def pairEval (b : ℕ) (x y : ℚ) : (Sym2 (Fin (b+1)) → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ a : Fin (b+1), ∑ c : Fin (b+1), v (Sym2.mk a c) * (x ^ a.val * y ^ c.val)
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t v := by simp [Finset.mul_sum, mul_assoc]

private theorem pairEval_coeffV (b : ℕ) (p : Polynomial ℚ) (hp : p.natDegree ≤ b) (x y : ℚ) :
    pairEval b x y (coeffV b p) = p.eval x * p.eval y := by
  have he (z : ℚ) : p.eval z = ∑ a : Fin (b + 1), p.coeff a.val * z ^ a.val := by
    exact (eval_eq_sum_range' (Nat.lt_succ_of_le hp) z).trans
      (Fin.sum_univ_eq_sum_range (fun a => p.coeff a * z ^ a) (b+1)).symm
  rw [he x, he y, Finset.sum_mul]
  change (∑ a : Fin (b+1), ∑ c : Fin (b+1), (p.coeff a.val * p.coeff c.val) * (x ^ a.val * y ^ c.val)) = _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem triangularLI {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : Fin m → V) (E : Fin m → V →ₗ[ℚ] ℚ)
    (diag : ∀ i, E i (v i) ≠ 0) (off : ∀ i j, i < j → E j (v i) = 0) :
    LinearIndependent ℚ v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  by_contra hi
  let s := Finset.univ.filter (fun k : Fin m => g k ≠ 0)
  have hs : s.Nonempty := ⟨i, by simpa [s] using hi⟩
  let j := s.max' hs
  have hj : g j ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hsum : ∑ k, g k * E j (v k) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (fun z => E j z) h
  rw [Finset.sum_eq_single j] at hsum
  · exact (mul_ne_zero hj (diag j)) hsum
  · intro k _ hkj
    by_cases hk : g k = 0
    · simp [hk]
    · have hle : k ≤ j := s.le_max' k (by simpa [s] using hk)
      simp [off k j (lt_of_le_of_ne hle hkj)]
  · simp

/-- Skew two-family bound when the first family consists of pairs. -/
theorem skewPairBound {n b m : ℕ} (x y : Fin m → Fin n) (B : Fin m → Finset (Fin n))
    (hc : ∀ i, (B i).card = b) (hd : ∀ i, x i ≠ y i ∧ x i ∉ B i ∧ y i ∉ B i)
    (hs : ∀ i j, i < j → x j ∈ B i ∨ y j ∈ B i) : m ≤ (b+2).choose 2 := by
  classical
  have deg (i) : (rootP (B i)).natDegree ≤ b := (hc i) ▸ rootP_deg (B i)
  have ind : LinearIndependent ℚ (fun i => coeffV b (rootP (B i))) := by
    apply triangularLI _ (fun j => pairEval b (x j).val (y j).val)
    · intro i
      rw [pairEval_coeffV _ _ (deg i)]
      exact mul_ne_zero (mt (rootP_zero _ _).mp (hd i).2.1) (mt (rootP_zero _ _).mp (hd i).2.2)
    · intro i j hij
      rw [pairEval_coeffV _ _ (deg i), mul_eq_zero]
      exact (hs i j hij).imp (rootP_zero _ _).mpr (rootP_zero _ _).mpr
  simpa only [Module.finrank_pi, Sym2.card, Fintype.card_fin] using ind.fintype_card_le_finrank

end RendezvousKSets
