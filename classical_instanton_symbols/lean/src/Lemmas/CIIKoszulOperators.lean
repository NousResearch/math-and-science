import Lemmas.LefschetzInjective
namespace CartanClassicalInstantonSymbols
/-! Coefficients of sⁿ t^(m-n) use integer slots and vanish outside [0,m].
Order the distinguished pair first; the other pairs retain their order. Moving
whole pairs does not change the signs in the even operator `ciiL`. -/
abbrev CiiKArray (q : ℕ) := ℤ → CiiWord q → ℝ
noncomputable def ciiKD {q} (j : Fin q) (f : CiiKArray q) (n : ℤ) (x : CiiWord q) : ℝ :=
  if x j = 0 then 0 else if x j = 1 then f (n-1) (Function.update x j 0) else if x j = 2 then f n (Function.update x j 0) else f (n-1) (Function.update x j 2) - f n (Function.update x j 1)
noncomputable def ciiKL {q} (f : CiiKArray q) (n : ℤ) := ciiL (f n)
theorem ciiK_degree_update {q : ℕ} (j : Fin q) (x : CiiWord q) (v : Fin 4) : ciiDegree (Function.update x j v) + ciiWeight (x j) = ciiDegree x + ciiWeight v := by
  classical
  unfold ciiDegree
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ (fun i => ciiWeight (x i)) (Finset.mem_univ j)]
  simp only [Function.update_self]
  have he : (∑ i ∈ Finset.univ.erase j, ciiWeight (Function.update x j v i)) = ∑ i ∈ Finset.univ.erase j, ciiWeight (x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [he]; omega
theorem ciiKD_sq {q} (j : Fin q) (f : CiiKArray q) : ciiKD j (ciiKD j f) = 0 := by
  funext n x
  generalize he : x j = v
  fin_cases v <;> norm_num [ciiKD,he,Function.update_idem]
private theorem kd_raise {q} (i j : Fin q) (f : CiiKArray q) (n : ℤ) (x : CiiWord q) : ciiKD j (fun a => ciiRaise i (f a)) n x = ciiRaise i (ciiKD j f n) x := by
  by_cases h : j = i
  · subst i
    generalize he : x j = v
    fin_cases v <;> norm_num [ciiKD,ciiRaise,he,Function.update_idem]
  · by_cases hi : x i = 3 <;> generalize he : x j = v <;> fin_cases v <;> norm_num [ciiKD,ciiRaise,hi,he,h,Ne.symm h,Function.update_comm h]
theorem ciiKD_comm {q} (j : Fin q) (f : CiiKArray q) : ciiKD j (ciiKL f) = ciiKL (ciiKD j f) := by
  funext n x
  change _ = (∑ i, ciiRaise i (ciiKD j f n)) x
  simp only [Finset.sum_apply]
  simp_rw [← kd_raise _ j f n x]
  generalize he : x j = v
  fin_cases v <;> norm_num [ciiKD, ciiKL, ciiL,he, Finset.sum_apply,Finset.sum_sub_distrib]
end CartanClassicalInstantonSymbols
