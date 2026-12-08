import Lemmas.CIIKoszulOrdered
namespace CartanClassicalInstantonSymbols
abbrev CiiKCArray (q : ℕ) := ℤ → CiiWord q → ℂ
def ciiKCHom {q} (m r : ℤ) (f : CiiKCArray q) := ∀ n x, (n < 0 ∨ m < n ∨ (ciiDegree x : ℤ) ≠ r) → f n x = 0
/-! The canonical real coordinate gives (s e_{j,0}+t e_{j,1})/2 in complex coordinates. -/
noncomputable def ciiKCD {q} (j : Fin q) (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : ℂ :=
  ((ciiKSign j x : ℝ) : ℂ) * (if x j = 0 then 0 else if x j = 1 then f (n-1) (Function.update x j 0) else if x j = 2 then f n (Function.update x j 0) else f (n-1) (Function.update x j 2) - f n (Function.update x j 1)) / 2
noncomputable def ciiKCL {q} (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : ℂ := ∑ i, if x i = 3 then f n (Function.update x i 0) else 0
private def R {q} (f : CiiKCArray q) : CiiKArray q := fun n x => (f n x).re
private def I {q} (f : CiiKCArray q) : CiiKArray q := fun n x => (f n x).im
private def Z {q} (f g : CiiKArray q) : CiiKCArray q := fun n x => ⟨f n x,g n x⟩
private lemma dre {q} (j : Fin q) (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : (ciiKCD j f n x).re = ciiKOrderedD j (R f) n x / 2 := by
  generalize he : x j = v
  fin_cases v <;> norm_num [ciiKCD,ciiKOrderedD,ciiKSignOp,ciiKD,he,R,Complex.div_re,Complex.mul_re,Complex.normSq_ofNat]
private lemma dim' {q} (j : Fin q) (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : (ciiKCD j f n x).im = ciiKOrderedD j (I f) n x / 2 := by
  generalize he : x j = v
  fin_cases v <;> norm_num [ciiKCD,ciiKOrderedD,ciiKSignOp,ciiKD,he,I,Complex.div_im,Complex.mul_im,Complex.normSq_ofNat]
private lemma lre {q} (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : (ciiKCL f n x).re = ciiKL (R f) n x := by
  simp only [ciiKCL,Complex.re_sum,ciiKL,ciiL,Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _; by_cases h : x i = 3 <;> simp [ciiRaise,h,R]
private lemma lim' {q} (f : CiiKCArray q) (n : ℤ) (x : CiiWord q) : (ciiKCL f n x).im = ciiKL (I f) n x := by
  simp only [ciiKCL,Complex.im_sum,ciiKL,ciiL,Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _; by_cases h : x i = 3 <;> simp [ciiRaise,h,I]
private lemma ldouble {q} (f : CiiKArray q) (n : ℤ) (x : CiiWord q) : ciiKL (f+f) n x = ciiKL f n x + ciiKL f n x := by
  simp only [ciiKL,ciiL,Finset.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; by_cases h : x i = 3 <;> simp [ciiRaise,h]
private lemma ddouble {q} (j : Fin q) (f : CiiKArray q) (n : ℤ) (x : CiiWord q) : ciiKOrderedD j (f+f) n x = ciiKOrderedD j f n x + ciiKOrderedD j f n x := by
  generalize he : x j = v; fin_cases v <;> norm_num [ciiKOrderedD,ciiKSignOp,ciiKD,he] <;> ring
private lemma rmem {q} {m r} {f : CiiKCArray q} (hf : ciiKCHom m r f) : R f ∈ ciiKSpace q m r := by intro n x h; simp [R,hf n x h]
private lemma imem {q} {m r} {f : CiiKCArray q} (hf : ciiKCHom m r f) : I f ∈ ciiKSpace q m r := by intro n x h; simp [I,hf n x h]
private lemma zmem {q} {m r} {f g : CiiKArray q} (hf : f ∈ ciiKSpace q m r) (hg : g ∈ ciiKSpace q m r) : ciiKCHom m r (Z f g) := by intro n x h; apply Complex.ext <;> first | exact hf n x h | exact hg n x h
theorem ciiKC_primitive_exact {q k : ℕ} (j : Fin q) (hk : k < q) (hk₁ : 0 < k) {a b : CiiKCArray q} (ha : ciiKCHom k k a) (hb : ciiKCHom ((k:ℤ)+1) ((k:ℤ)-1) b) (h : ciiKCD j a = ciiKCL b) : ∃ δ, ciiKCHom ((k:ℤ)-1) ((k:ℤ)-1) δ ∧ ∃ γ, ciiKCHom k ((k:ℤ)-2) γ ∧ a = ciiKCL γ + ciiKCD j δ := by
  have hr : ciiKOrderedD j (R a) = ciiKL (R b + R b) := by
    funext n x; have H := congrArg Complex.re (congrFun (congrFun h n) x)
    rw [dre,lre] at H; rw [ldouble]; linarith
  have hi : ciiKOrderedD j (I a) = ciiKL (I b + I b) := by
    funext n x; have H := congrArg Complex.im (congrFun (congrFun h n) x)
    rw [dim',lim'] at H; rw [ldouble]; linarith
  obtain ⟨dr,hdr,gr,hgr,er⟩ := ciiK_ordered_exact j hk hk₁ (rmem ha) ((ciiKSpace _ _ _).add_mem (rmem hb) (rmem hb)) hr
  obtain ⟨di,hdi,gi,hgi,ei⟩ := ciiK_ordered_exact j hk hk₁ (imem ha) ((ciiKSpace _ _ _).add_mem (imem hb) (imem hb)) hi
  refine ⟨Z (dr+dr) (di+di),zmem ((ciiKSpace _ _ _).add_mem hdr hdr) ((ciiKSpace _ _ _).add_mem hdi hdi),Z gr gi,zmem hgr hgi,?_⟩
  funext n x; apply Complex.ext
  · change R a n x = (ciiKCL (Z gr gi) n x + ciiKCD j (Z (dr+dr) (di+di)) n x).re
    rw [Complex.add_re,lre,dre]; change _ = ciiKL gr n x + ciiKOrderedD j (dr+dr) n x / 2
    rw [ddouble]; have H := congrFun (congrFun er n) x; change _ = ciiKL gr n x + ciiKOrderedD j dr n x at H; linarith
  · change I a n x = (ciiKCL (Z gr gi) n x + ciiKCD j (Z (dr+dr) (di+di)) n x).im
    rw [Complex.add_im,lim',dim']; change _ = ciiKL gi n x + ciiKOrderedD j (di+di) n x / 2
    rw [ddouble]; have H := congrFun (congrFun ei n) x; change _ = ciiKL gi n x + ciiKOrderedD j di n x at H; linarith
end CartanClassicalInstantonSymbols
