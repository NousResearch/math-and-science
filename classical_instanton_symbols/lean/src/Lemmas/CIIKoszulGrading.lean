import Lemmas.CIIKoszulSyzygy
namespace CartanClassicalInstantonSymbols
theorem ciiKD_mem {q} (j : Fin q) {m r : ℤ} {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) : ciiKD j f ∈ ciiKSpace q (m+1) (r+1) := by
  intro n x hout
  have d0 := ciiK_degree_update j x 0
  have d1 := ciiK_degree_update j x 1
  have d2 := ciiK_degree_update j x 2
  generalize he : x j = v at d0 d1 d2
  fin_cases v <;> norm_num [ciiWeight] at d0 d1 d2 <;> norm_num [ciiKD,he]
  · apply hf; omega
  · apply hf; omega
  · rw [hf (n-1) _ (by omega), hf n _ (by omega),sub_self]
theorem ciiKL_mem {q} {m r : ℤ} {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) : ciiKL f ∈ ciiKSpace q m (r+2) := by
  intro n x hout
  simp only [ciiKL,ciiL,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x i = 3
  · have H := ciiK_degree_update i x 0
    norm_num [hi,ciiWeight] at H
    simp only [ciiRaise,hi,ite_true]; apply hf; omega
  · simp [ciiRaise,hi]
noncomputable def ciiKDmap {q} (j : Fin q) (m r m' r' : ℤ) (hm : m'=m+1 := by omega) (hr : r'=r+1 := by omega) : ciiKSpace q m r →+ ciiKSpace q m' r' where
  toFun f := ⟨ciiKD j f.val,by rw [hm,hr]; exact ciiKD_mem j f.property⟩
  map_zero' := by apply Subtype.ext; funext n x; generalize he : x j = v; fin_cases v <;> norm_num [ciiKD,he]
  map_add' f g := by apply Subtype.ext; funext n x; generalize he : x j = v; fin_cases v <;> norm_num [ciiKD,he]; ring
noncomputable def ciiKLmap {q : ℕ} (m r m' r' : ℤ) (hm : m'=m := by omega) (hr : r'=r+2 := by omega) : ciiKSpace q m r →+ ciiKSpace q m' r' where
  toFun f := ⟨ciiKL f.val,by rw [hm,hr]; exact ciiKL_mem f.property⟩
  map_zero' := by apply Subtype.ext; funext n x; simp [ciiKL,ciiL,ciiRaise,Finset.sum_apply]
  map_add' f g := by
    apply Subtype.ext; funext n x
    change (∑ i, ciiRaise i ((f.val + g.val) n)) x = (∑ i, ciiRaise i (f.val n)) x + (∑ i, ciiRaise i (g.val n)) x
    simp only [Finset.sum_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; by_cases h : x i = 3 <;> simp [ciiRaise,h]
theorem ciiKLmap_inj {q k : ℕ} (hk : k < q) (m m' r' : ℤ) (hm : m'=m := by omega) (hr : r'=(k:ℤ)+2 := by omega) : Function.Injective (ciiKLmap (q:=q) m k m' r' hm hr) := by
  apply (injective_iff_map_eq_zero _).2
  intro f h
  apply Subtype.ext
  funext n
  apply cii_lefschetz_injective hk (f.val n)
  · intro x hx
    apply f.property; exact Or.inr (Or.inr (by exact_mod_cast hx))
  · exact congrFun (congrArg Subtype.val h) n
end CartanClassicalInstantonSymbols
