import Lemmas.CIIKoszulComplex
namespace CartanClassicalInstantonSymbols
private def raiseC {q} (i : Fin q) (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : ℂ := if x i = 3 then f n (Function.update x i 0) else 0
private lemma pref_at {q} (j : Fin q) (x : CiiWord q) (v : Fin 4) : ciiKSign j (Function.update x j v) = ciiKSign j x := by
  unfold ciiKSign; congr 1; apply Finset.sum_congr rfl; intro i hi
  rw [Function.update_of_ne (ne_of_lt (Finset.mem_Iio.mp hi))]
private lemma pref_even {q} (j i : Fin q) (x : CiiWord q) (hi : x i = 3) : ciiKSign j (Function.update x i 0) = ciiKSign j x := by
  unfold ciiKSign; simp only [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro l _; by_cases hl : l=i
  · subst l; norm_num [hi,ciiWeight]
  · rw [Function.update_of_ne hl]
private lemma cRaise_comm {q} (i j : Fin q) (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : ciiKCD j (raiseC i f) n x = raiseC i (ciiKCD j f) n x := by
  by_cases h : j=i
  · subst i; generalize he : x j=v; fin_cases v <;> norm_num [ciiKCD,raiseC,he]
  · by_cases hi : x i=3 <;> generalize he : x j=v <;> fin_cases v <;> norm_num [ciiKCD,raiseC,he,hi,h,Ne.symm h,Function.update_comm h,pref_even j i x]
theorem ciiKCD_comm {q} (j : Fin q) (f : CiiKCArray q) : ciiKCD j (ciiKCL f) = ciiKCL (ciiKCD j f) := by
  funext n x
  change _ = ∑ i, raiseC i (ciiKCD j f) n x
  simp_rw [← cRaise_comm _ j f n x]
  generalize he : x j=v
  fin_cases v <;> norm_num [ciiKCD,raiseC,ciiKCL,he,Finset.mul_sum,Finset.sum_div,Finset.sum_sub_distrib,mul_sub,sub_div]
theorem ciiKCD_sq {q} (j : Fin q) (f : CiiKCArray q) : ciiKCD j (ciiKCD j f) = 0 := by
  funext n x; generalize he : x j=v
  fin_cases v <;> norm_num [ciiKCD,he,Function.update_idem,pref_at]
theorem ciiKCD_add {q} (j : Fin q) (f g : CiiKCArray q) : ciiKCD j (f+g) = ciiKCD j f + ciiKCD j g := by
  funext n x; generalize he : x j=v; fin_cases v <;> norm_num [ciiKCD,he] <;> ring
theorem ciiKCD_mem {q} (j : Fin q) {m r} {f : CiiKCArray q} (hf : ciiKCHom m r f) : ciiKCHom (m+1) (r+1) (ciiKCD j f) := by
  intro n x hout
  have d0 := ciiK_degree_update j x 0
  have d1 := ciiK_degree_update j x 1
  have d2 := ciiK_degree_update j x 2
  generalize he : x j = v at d0 d1 d2
  fin_cases v <;> norm_num [ciiWeight] at d0 d1 d2 <;> norm_num [ciiKCD,he]
  · rw [hf (n-1) _ (by omega)]; simp
  · rw [hf n _ (by omega)]; simp
  · rw [hf (n-1) _ (by omega),hf n _ (by omega)]; simp
theorem ciiKC_exact_iff {q k : ℕ} (j : Fin q) (hk : k < q) (hk₁ : 0 < k) {a : CiiKCArray q} (ha : ciiKCHom k k a) : (∃ b, ciiKCHom ((k:ℤ)+1) ((k:ℤ)-1) b ∧ ciiKCD j a = ciiKCL b) ↔ (∃ δ, ciiKCHom ((k:ℤ)-1) ((k:ℤ)-1) δ ∧ ∃ γ, ciiKCHom k ((k:ℤ)-2) γ ∧ a = ciiKCL γ + ciiKCD j δ) := by
  constructor
  · rintro ⟨b,hb,h⟩; exact ciiKC_primitive_exact j hk hk₁ ha hb h
  · rintro ⟨δ,_,γ,hγ,he⟩
    refine ⟨ciiKCD j γ,?_,?_⟩
    · convert ciiKCD_mem j hγ using 1; omega
    · rw [he,ciiKCD_add,ciiKCD_sq,add_zero,ciiKCD_comm]
end CartanClassicalInstantonSymbols
