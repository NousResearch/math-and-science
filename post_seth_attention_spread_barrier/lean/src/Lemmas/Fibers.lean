import Lemmas.BlockDomain

private theorem sbFiberConsSum {α : Type} [Fintype α] {m : ℕ} (f : (Fin (m+1) → α) → ℝ) :
    ∑ x, f x = ∑ b : α, ∑ xs : Fin m → α, f (Fin.cons b xs) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => α)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sbFiberOne (u : Fin 6) (g : Bool → ℝ) :
    ∑ v, g (sbHit u v) = 2 * ∑ b, g b := by
  fin_cases u <;> norm_num [Fin.sum_univ_succ, Fintype.sum_bool, sbHit, Fin.isValue] <;> ring

private theorem sbFiberRow {m : ℕ} (u : SBRow m) (f : SBCube m → ℝ) :
    ∑ v : SBCol m, f (sbBits u v) = (2:ℝ)^m * ∑ x, f x := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  | succ m ih =>
    have he (v₀ : Fin 4) (v : SBCol m) : sbBits u (Fin.cons v₀ v) =
        Fin.cons (sbHit (u 0) v₀) (sbBits (fun j => u j.succ) v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    calc
      _ = ∑ v₀ : Fin 4, ∑ v : SBCol m, f (sbBits u (Fin.cons v₀ v)) := sbFiberConsSum _
      _ = ∑ v₀ : Fin 4, (2:ℝ)^m * ∑ x : SBCube m, f (Fin.cons (sbHit (u 0) v₀) x) := by
        apply Finset.sum_congr rfl
        intro v₀ _
        simp_rw [he]
        exact ih (fun j => u j.succ) (fun x => f (Fin.cons (sbHit (u 0) v₀) x))
      _ = (2:ℝ)^m * (2 * ∑ b : Bool, ∑ x : SBCube m, f (Fin.cons b x)) := by
        rw [← Finset.mul_sum]
        exact congrArg ((2:ℝ)^m * ·) (sbFiberOne (u 0) (fun b => ∑ x : SBCube m, f (Fin.cons b x)))
      _ = _ := by rw [← sbFiberConsSum, pow_succ, mul_assoc]

theorem sb_fibers {m : ℕ} (f : SBCube m → ℝ) : (∑ u : SBRow m, ∑ v : SBCol m, f (sbBits u v)) = (12:ℝ)^m * ∑ x, f x := by
  simp_rw [sbFiberRow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]
  norm_num
