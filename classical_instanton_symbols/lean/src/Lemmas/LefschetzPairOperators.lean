import Mathlib
namespace CartanClassicalInstantonSymbols
abbrev CiiWord (q : ℕ) := Fin q → Fin 4
def ciiWeight (x : Fin 4) : ℕ := if x=0 then 0 else if x=3 then 2 else 1
def ciiDegree {q : ℕ} (x : CiiWord q) : ℕ := ∑ i, ciiWeight (x i)
noncomputable def ciiRaise {q : ℕ} (i : Fin q) (f : CiiWord q → ℝ) (x : CiiWord q) := if x i = 3 then f (Function.update x i 0) else 0
noncomputable def ciiLower {q : ℕ} (i : Fin q) (f : CiiWord q → ℝ) (x : CiiWord q) := if x i = 0 then f (Function.update x i 3) else 0
noncomputable def ciiL {q : ℕ} (f : CiiWord q → ℝ) : CiiWord q → ℝ := ∑ i, ciiRaise i f
noncomputable def ciiC {q : ℕ} (f : CiiWord q → ℝ) : CiiWord q → ℝ := ∑ i, ciiLower i f
private lemma offdiag {q} {i j : Fin q} (h : i ≠ j) (f : CiiWord q → ℝ) (x : CiiWord q) : ciiLower i (ciiRaise j f) x = ciiRaise j (ciiLower i f) x := by
  by_cases hi : x i=0 <;> by_cases hj : x j=3 <;> simp [ciiRaise,ciiLower,hi,hj,h,Ne.symm h,Function.update_comm h]
private lemma diag {q} (i : Fin q) (f : CiiWord q → ℝ) (x : CiiWord q) : ciiLower i (ciiRaise i f) x - ciiRaise i (ciiLower i f) x = (1 - (ciiWeight (x i):ℝ)) * f x := by
  by_cases hi : x i=0
  · have H : Function.update x i 0 = x := hi ▸ Function.update_eq_self i x
    simp [ciiRaise,ciiLower,hi,ciiWeight,H]
  · by_cases hj : x i=3
    · have H : Function.update x i 3 = x := hj ▸ Function.update_eq_self i x
      norm_num [ciiRaise,ciiLower,hj,ciiWeight,H]
    · simp [ciiRaise,ciiLower,hi,hj,ciiWeight]
theorem cii_pair_commutator {q : ℕ} (f : CiiWord q → ℝ) (x : CiiWord q) : ciiC (ciiL f) x - ciiL (ciiC f) x = ((q:ℝ) - ciiDegree x) * f x := by
  classical
  have h1 : ciiC (ciiL f) x = ∑ i, ∑ j, ciiLower i (ciiRaise j f) x := by
    simp only [ciiC,Finset.sum_apply]; apply Finset.sum_congr rfl; intro i _; by_cases h : x i=0 <;> simp [ciiL,ciiLower,h]
  have h2 : ciiL (ciiC f) x = ∑ i, ∑ j, ciiRaise j (ciiLower i f) x := by
    rw [Finset.sum_comm]; simp only [ciiL,Finset.sum_apply]; apply Finset.sum_congr rfl; intro j _; by_cases h : x j=3 <;> simp [ciiC,ciiRaise,h]
  rw [h1,h2, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, ((1:ℝ) - ciiWeight (x i)) * f x := by
      apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
      · exact diag i f x
      · intro j _ hj; rw [offdiag (Ne.symm hj),sub_self]
      · simp
    _ = _ := by simp [← Finset.sum_mul,Finset.sum_sub_distrib,ciiDegree]
end CartanClassicalInstantonSymbols
