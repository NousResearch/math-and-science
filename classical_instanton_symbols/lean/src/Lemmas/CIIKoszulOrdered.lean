import Lemmas.CIIKoszulPrimitive
namespace CartanClassicalInstantonSymbols
noncomputable def ciiKSign {q} (j : Fin q) (x : CiiWord q) : ℝ := (-1:ℝ)^(∑ i ∈ Finset.Iio j, ciiWeight (x i))
private lemma sign_update {q} (j : Fin q) (x : CiiWord q) (v : Fin 4) : ciiKSign j (Function.update x j v) = ciiKSign j x := by
  unfold ciiKSign; congr 1; apply Finset.sum_congr rfl; intro i hi
  rw [Function.update_of_ne (ne_of_lt (Finset.mem_Iio.mp hi))]
private lemma sign_pair {q} (j i : Fin q) (x : CiiWord q) (hi : x i = 3) : ciiKSign j (Function.update x i 0) = ciiKSign j x := by
  unfold ciiKSign; simp only [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro l _; by_cases hl : l=i
  · subst l; norm_num [hi,ciiWeight]
  · rw [Function.update_of_ne hl]
private lemma sign_sq {q} (j : Fin q) (x : CiiWord q) : ciiKSign j x * ciiKSign j x = 1 := by
  unfold ciiKSign; rw [← mul_pow]; norm_num
noncomputable def ciiKSignOp {q} (j : Fin q) (f : CiiKArray q) : CiiKArray q := fun n x => ciiKSign j x * f n x
private lemma smem {q} (j : Fin q) {m r : ℤ} {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) : ciiKSignOp j f ∈ ciiKSpace q m r := by
  intro n x h; simp [ciiKSignOp,hf n x h]
private lemma sinvol {q} (j : Fin q) (f : CiiKArray q) : ciiKSignOp j (ciiKSignOp j f) = f := by
  funext n x; simp [ciiKSignOp,← mul_assoc,sign_sq]
private lemma sdcomm {q} (j : Fin q) (f : CiiKArray q) : ciiKD j (ciiKSignOp j f) = ciiKSignOp j (ciiKD j f) := by
  funext n x; generalize he : x j = v
  fin_cases v <;> norm_num [ciiKD,ciiKSignOp,he,sign_update,mul_sub]
private lemma slcomm {q} (j : Fin q) (f : CiiKArray q) : ciiKL (ciiKSignOp j f) = ciiKSignOp j (ciiKL f) := by
  funext n x; simp only [ciiKL,ciiL,Finset.sum_apply,ciiKSignOp,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; by_cases h : x i = 3 <;> simp [ciiRaise,ciiKSignOp,h,sign_pair j i x]
/-! Differential in the original increasing order of all 2q single indices. -/
noncomputable def ciiKOrderedD {q} (j : Fin q) (f : CiiKArray q) := ciiKSignOp j (ciiKD j f)
theorem ciiKOrderedD_comm {q} (j : Fin q) (f : CiiKArray q) : ciiKOrderedD j (ciiKL f) = ciiKL (ciiKOrderedD j f) := by rw [ciiKOrderedD,ciiKD_comm,← slcomm]; rfl
theorem ciiKOrderedD_sq {q} (j : Fin q) (f : CiiKArray q) : ciiKOrderedD j (ciiKOrderedD j f) = 0 := by simp [ciiKOrderedD,sdcomm,sinvol,ciiKD_sq]
theorem ciiKOrderedD_mem {q} (j : Fin q) {m r : ℤ} {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) : ciiKOrderedD j f ∈ ciiKSpace q (m+1) (r+1) := smem j (ciiKD_mem j hf)
theorem ciiK_ordered_exact {q k : ℕ} (j : Fin q) (hk : k < q) (hk₁ : 0 < k) {a b : CiiKArray q} (ha : a ∈ ciiKSpace q k k) (hb : b ∈ ciiKSpace q ((k:ℤ)+1) ((k:ℤ)-1)) (h : ciiKOrderedD j a = ciiKL b) : ∃ δ ∈ ciiKSpace q ((k:ℤ)-1) ((k:ℤ)-1), ∃ γ ∈ ciiKSpace q k ((k:ℤ)-2), a = ciiKL γ + ciiKOrderedD j δ := by
  have h' := congrArg (ciiKSignOp j) h
  simp only [ciiKOrderedD,sinvol,← slcomm] at h'
  obtain ⟨δ,hδ,γ,hγ,he⟩ := ciiK_primitive_exact j hk hk₁ ha (smem j hb) h'
  exact ⟨ciiKSignOp j δ,smem j hδ,γ,hγ,by simpa only [ciiKOrderedD,sdcomm,sinvol] using he⟩
end CartanClassicalInstantonSymbols
