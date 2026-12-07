import Mathlib
open Polynomial

theorem srNormCenters {K : Type} [Field K] {q : ℕ} (hq : 2 ≤ q) (b c d : Fin (q-1) → K) (hp : (∏ i, (1 - Polynomial.C (b i)*Polynomial.X + Polynomial.X^q * (Polynomial.C (c i)+Polynomial.C (d i)*Polynomial.X))) = (1-Polynomial.X^(q^2-1) : Polynomial K)) : ∀ i, b i = 0 := by
  classical
  let g (i : Fin (q-1)) : K[X] := 1 - C (b i) * X
  let P : K[X] := ∏ i, g i
  let I : Ideal K[X] := Ideal.span {(X : K[X]) ^ q}
  let π := Ideal.Quotient.mk I
  have hn : q ≤ q^2-1 := by
    have := Nat.mul_le_mul_right q hq
    rw [sq]; omega
  have hx : π (X ^ q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hy : π (X ^ (q^2-1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hn))
  have hm := congrArg (fun p => π p) hp
  change π (∏ i, (g i + X^q*(C (c i)+C (d i)*X))) = π (1-X^(q^2-1)) at hm
  simp only [map_prod, map_add, map_mul, map_sub, hx, hy, zero_mul, add_zero, map_one, sub_zero] at hm
  have hdiv : X ^ q ∣ P - 1 := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change π (P - 1) = 0
    simpa [P, map_prod] using sub_eq_zero.mpr hm
  have hP : P.natDegree ≤ q-1 := by
    calc
      P.natDegree ≤ ∑ i, (g i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin (q-1), 1 := Finset.sum_le_sum fun i _ => (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_le (b i) (X : K[X])))
      _ = q-1 := by simp
  have he : P = 1 := by
    by_contra h
    have hdeg := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr h)
    have hub := natDegree_sub_le P 1
    simp only [natDegree_X_pow] at hdeg
    simp at hub
    omega
  intro i
  by_contra hb
  have hv := congrArg (fun p : K[X] => p.eval (b i)⁻¹) he
  change (∏ j, g j).eval (b i)⁻¹ = (1 : K[X]).eval (b i)⁻¹ at hv
  rw [eval_prod, eval_one] at hv
  have hz : (∏ j, (g j).eval (b i)⁻¹) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hb])
  exact zero_ne_one (hz.symm.trans hv)
