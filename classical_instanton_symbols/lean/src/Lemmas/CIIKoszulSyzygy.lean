import Lemmas.CIIKoszulOperators
namespace CartanClassicalInstantonSymbols
/-! Signed grading includes the zero space in negative exterior degree. -/
def ciiKSpace (q : ℕ) (m r : ℤ) : AddSubgroup (CiiKArray q) where
  carrier := {f | ∀ n x, (n < 0 ∨ m < n ∨ (ciiDegree x : ℤ) ≠ r) → f n x = 0}
  zero_mem' := by intro n x h; rfl
  add_mem' := by intro f g hf hg n x h; change f n x + g n x = 0; rw [hf n x h,hg n x h,add_zero]
  neg_mem' := by intro f hf n x h; change -(f n x) = 0; rw [hf n x h,neg_zero]
/-! With the distinguished states ordered (empty, first, second, both), d is
(0,sA,tA,sC−tB). At positive polynomial degree, every top coefficient
splits into its constant-in-s term and its s-multiple. -/
noncomputable def ciiKH {q} (j : Fin q) (f : CiiKArray q) (n : ℤ) (x : CiiWord q) : ℝ :=
  if n < 0 then 0 else if x j = 0 then f (n+1) (Function.update x j 1) else if x j = 1 then (if n=0 then -f n (Function.update x j 3) else 0) else if x j = 2 then f (n+1) (Function.update x j 3) else 0
private theorem h_mem {q} (j : Fin q) {m r : ℤ} (hm : 0 < m) {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) : ciiKH j f ∈ ciiKSpace q (m-1) (r-1) := by
  intro n x hout
  by_cases hn : n < 0
  · simp [ciiKH,hn]
  have d1 := ciiK_degree_update j x 1
  have d3 := ciiK_degree_update j x 3
  generalize he : x j = v at d1 d3
  fin_cases v <;> norm_num [ciiWeight] at d1 d3 <;> norm_num [ciiKH,hn,he]
  · apply hf; omega
  · intro hn0; apply hf; omega
  · apply hf; omega
private theorem dh_cycle {q} (j : Fin q) {m r : ℤ} {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) (hc : ciiKD j f = 0) : ciiKD j (ciiKH j f) = f := by
  funext n x
  have A (a : ℤ) : f a (Function.update x j 0) = 0 := by
    have H := congrFun (congrFun hc a) (Function.update x j 2)
    simpa [ciiKD,Function.update_idem] using H
  have BC (a : ℤ) : f (a-1) (Function.update x j 2) = f a (Function.update x j 1) := by
    have H := congrFun (congrFun hc a) (Function.update x j 3)
    simpa [ciiKD,Function.update_idem,sub_eq_zero] using H
  have restore (v : Fin 4) (h : x j = v) : Function.update x j v = x := h ▸ Function.update_eq_self j x
  by_cases hn : n < 0
  · have hn' : n-1<0 := by omega
    rw [hf n x (Or.inl hn)]
    generalize he : x j = v
    fin_cases v <;> norm_num [ciiKD,ciiKH,he,hn,hn']
  generalize he : x j = v
  fin_cases v
  · simpa [ciiKD,he,restore 0 he] using (A n).symm
  · by_cases hz : n=0
    · subst n
      have H := BC 0
      rw [restore 1 he,hf (0-1) (Function.update x j 2) (Or.inl (by norm_num))] at H
      simpa [ciiKD,ciiKH,he] using H
    · have hpos : ¬ n-1 < 0 := by omega
      simp [ciiKD,ciiKH,he,hpos,Function.update_idem,restore 1 he]
  · have H := (BC (n+1)).symm
    simpa [ciiKD,ciiKH,he,hn,Function.update_idem,restore 2 he] using H
  · by_cases hz : n=0
    · subst n; simp [ciiKD,ciiKH,he,Function.update_idem,restore 3 he]
    · have hpos : ¬ n-1 < 0 := by omega
      simp [ciiKD,ciiKH,he,hn,hpos,hz,Function.update_idem,restore 3 he]
theorem ciiK_syzygy {q : ℕ} (j : Fin q) {m r : ℤ} (hm : 0 < m) {f : CiiKArray q} (hf : f ∈ ciiKSpace q m r) (hc : ciiKD j f = 0) : ∃ g ∈ ciiKSpace q (m-1) (r-1), ciiKD j g = f := ⟨ciiKH j f,h_mem j hm hf,dh_cycle j hf hc⟩
end CartanClassicalInstantonSymbols
