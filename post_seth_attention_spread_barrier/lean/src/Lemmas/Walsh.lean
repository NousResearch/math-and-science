import Lemmas.CubeSlices
private theorem sbKernel {m : ℕ} (x y : SBCube m) : (∑ I : Finset (Fin m), sbChar I y * sbChar I x) = if y=x then (2:ℝ)^m else 0 := by
  classical
  let s : SBCube m → Fin m → ℝ := fun z j => if z j then -1 else 1
  have hprod := Finset.prod_one_add (f:=fun i => s y i * s x i) (Finset.univ : Finset (Fin m))
  simp only [Finset.powerset_univ, Finset.prod_mul_distrib] at hprod
  change (∑ I : Finset (Fin m), (∏ i ∈ I, s y i)*(∏ i ∈ I, s x i)) = _
  rw [← hprod]
  by_cases h : y=x
  · subst y; rw [if_pos rfl]
    have he (i : Fin m) : 1 + s x i*s x i = 2 := by dsimp [s]; cases x i <;> norm_num
    simp [he]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by by_contra! hn; exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    dsimp [s]; cases hy : y i <;> cases hx : x i <;> simp_all
theorem sb_walsh {m : ℕ} (ψ : SBCube m → ℝ) (hn : (∑ x, |ψ x|) = 1) : (∀ x, ψ x = ∑ I : Finset (Fin m), sbCoeff ψ I * sbChar I x) ∧ (∀ I, |sbCoeff ψ I| ≤ 1/(2:ℝ)^m) := by
  classical
  constructor
  · intro x
    have he (I : Finset (Fin m)) : sbCoeff ψ I * sbChar I x = (∑ y, ψ y*(sbChar I y*sbChar I x))/(2:ℝ)^m := by
      rw [sbCoeff, div_mul_eq_mul_div, Finset.sum_mul]; simp only [mul_assoc]
    simp_rw [he]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sbKernel]
    simp [mul_ite]
  · intro I
    have ha (x : SBCube m) : |sbChar I x|=1 := by
      rw [sbChar, Finset.abs_prod]; apply Finset.prod_eq_one; intro i _; cases x i <;> norm_num
    rw [sbCoeff, abs_div, abs_of_pos (by positivity : 0<(2:ℝ)^m)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc _ ≤ ∑ x, |ψ x * sbChar I x| := Finset.abs_sum_le_sum_abs _ _
         _ = _ := by simp [abs_mul, ha, hn]
