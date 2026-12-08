import Lemmas.CIIQuadraticSpan
namespace CartanClassicalInstantonSymbols
variable {X Y M : Type*} [AddCommGroup M] [Module ℝ M]
noncomputable def ciiEvalComplex (E : M →ₗ[ℝ] (X → Y → ℝ)) (m : M) : X → Y → ℂ := fun x y => (E m x y : ℂ)
noncomputable def ciiEvalSpan (E : M →ₗ[ℝ] (X → Y → ℝ)) (K : Submodule ℝ M) : Submodule ℂ (X → Y → ℂ) := Submodule.span ℂ {f | ∃ m ∈ K, f = ciiEvalComplex E m}
lemma cii_complex_parts (E : M →ₗ[ℝ] (X → Y → ℝ)) (K : Submodule ℝ M) (f : X → Y → ℂ) : f ∈ ciiEvalSpan E K ↔ ∃ a ∈ K, ∃ b ∈ K, ∀ x y, f x y = ⟨E a x y,E b x y⟩ := by
  constructor
  · intro hf; induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨a,ha,rfl⟩ := hg; exact ⟨a,ha,0,K.zero_mem,by intro x y; apply Complex.ext <;> simp [ciiEvalComplex]⟩
    | zero => exact ⟨0,K.zero_mem,0,K.zero_mem,by intro x y; apply Complex.ext <;> simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a,ha,b,hb,h⟩ := hf; obtain ⟨c,hc,d,hd,k⟩ := hg
      exact ⟨a+c,K.add_mem ha hc,b+d,K.add_mem hb hd,by intro x y; simp [h,k]; rfl⟩
    | smul z f _ hf =>
      obtain ⟨a,ha,b,hb,h⟩ := hf
      refine ⟨z.re • a - z.im • b,K.sub_mem (K.smul_mem _ ha) (K.smul_mem _ hb),z.re • b + z.im • a,K.add_mem (K.smul_mem _ hb) (K.smul_mem _ ha),?_⟩
      intro x y; apply Complex.ext <;> simp [h,Complex.mul_re,Complex.mul_im]
  · rintro ⟨a,ha,b,hb,h⟩
    have he : f = ciiEvalComplex E a + Complex.I • ciiEvalComplex E b := by funext x y; apply Complex.ext <;> simp [h,ciiEvalComplex]
    rw [he]; apply Submodule.add_mem; exact Submodule.subset_span ⟨a,ha,rfl⟩; apply Submodule.smul_mem; exact Submodule.subset_span ⟨b,hb,rfl⟩
noncomputable def ciiEvalAtTwo (q : ℕ) : Alt (Fin q × Fin 4) 2 →ₗ[ℝ] (CiiInput q → CiiInput q → ℝ) where
  toFun w := fun x y => w ![x,y]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma cii_quadratic_parts {q : ℕ} (f : CiiQEval q) : f ∈ ciiColorSpan q ↔ ∃ a ∈ K_CII1 q, ∃ b ∈ K_CII1 q, ∀ x y, f x y = ⟨a ![x,y], b ![x,y]⟩ := by
  rw [← cii_quadratic_span]; exact cii_complex_parts (ciiEvalAtTwo q) (K_CII1 q) f
theorem cii_quadratic_descent {q : ℕ} (w : Alt (Fin q × Fin 4) 2) : ciiReval (fun x y => w ![x,y]) ∈ ciiColorSpan q ↔ w ∈ K_CII1 q := by
  rw [cii_quadratic_parts]; constructor
  · rintro ⟨a,ha,b,_,h⟩; have hw : w = a := by
      ext v; have he : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
      simpa only [ciiReval,Complex.ofReal_re,he] using congrArg Complex.re (h (v 0) (v 1))
    rwa [hw]
  · intro hw; exact ⟨w,hw,0,(K_CII1 q).zero_mem,by intro x y; rfl⟩
end CartanClassicalInstantonSymbols
