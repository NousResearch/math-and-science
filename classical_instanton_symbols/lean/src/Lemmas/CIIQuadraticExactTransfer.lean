import Lemmas.CIIQuadraticProducts
namespace CartanClassicalInstantonSymbols
variable {q k : ℕ}
lemma cii_ideal_parts (S : Submodule ℝ (Alt (Fin q × Fin 4) k)) (f : CiiEval q k) : f ∈ ciiEvalIdeal S ↔ ∃ a ∈ S, ∃ b ∈ S, ∀ v, f v = ⟨a v,b v⟩ := by
  constructor
  · intro hf; induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨a,ha,rfl⟩ := hg; exact ⟨a,ha,0,S.zero_mem,by intro v; rfl⟩
    | zero => exact ⟨0,S.zero_mem,0,S.zero_mem,by intro v; rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨a,ha,b,hb,h⟩ := hf; obtain ⟨c,hc,d,hd,j⟩ := hg
      exact ⟨a+c,S.add_mem ha hc,b+d,S.add_mem hb hd,by intro v; simp [h,j]; rfl⟩
    | smul z f _ hf =>
      obtain ⟨a,ha,b,hb,h⟩ := hf
      refine ⟨z.re • a - z.im • b,S.sub_mem (S.smul_mem _ ha) (S.smul_mem _ hb),z.re • b + z.im • a,S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha),?_⟩
      intro v; apply Complex.ext <;> simp [h,Complex.mul_re,Complex.mul_im]
  · rintro ⟨a,ha,b,hb,h⟩
    have he : f = ciiEv a + Complex.I • ciiEv b := by funext v; apply Complex.ext <;> simp [h,ciiEv]
    rw [he]; apply Submodule.add_mem; exact Submodule.subset_span ⟨a,ha,rfl⟩; apply Submodule.smul_mem; exact Submodule.subset_span ⟨b,hb,rfl⟩
lemma cii_ev_mem_iff (S : Submodule ℝ (Alt (Fin q × Fin 4) k)) (w : Alt (Fin q × Fin 4) k) : ciiEv w ∈ ciiEvalIdeal S ↔ w ∈ S := by
  rw [cii_ideal_parts]; constructor
  · rintro ⟨a,ha,b,_,h⟩; have hw : w = a := by ext v; exact congrArg Complex.re (h v)
    rwa [hw]
  · intro hw; exact ⟨w,hw,0,S.zero_mem,by intro v; rfl⟩
noncomputable def ciiSymEv (j : Fin q) : CiiEval q k →ₗ[ℂ] CiiEval q (k+1) := ciiWedgeE q k ((2:ℂ)⁻¹ • (⇑(ciiColor 0 (j,0)) + ⇑(ciiColor 1 (j,1))))
lemma cii_symbol_ev (j : Fin q) (w : Alt (Fin q × Fin 4) k) : ciiEv (wedge1 (Pi.single (j,0) 1) w) = ciiSymEv j (ciiEv w) := by
  rw [cii_ev_wedge]; unfold ciiSymEv; congr 2; funext x; simp [single_dotProduct,cii_symbol_color]
noncomputable def ciiClosedLift (j : Fin q) (k : ℕ) (S : Submodule ℂ (CiiEval q (k+1))) (T : Submodule ℂ (CiiEval q (k+2))) : Prop := ∀ f ∈ ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) (k+1))), ciiSymEv j f ∈ T → ∃ g ∈ ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k)), f - ciiSymEv j g ∈ S
lemma cii_lift_real (j : Fin q) (S : Submodule ℝ (Alt (Fin q × Fin 4) (k+1))) (T : Submodule ℝ (Alt (Fin q × Fin 4) (k+2))) (h : ciiClosedLift j k (ciiEvalIdeal S) (ciiEvalIdeal T)) (w : Alt (Fin q × Fin 4) (k+1)) (hw : wedge1 (Pi.single (j,0) 1) w ∈ T) : ∃ t, w - wedge1 (Pi.single (j,0) 1) t ∈ S := by
  obtain ⟨g,hg,hf⟩ := h (ciiEv w) ((cii_ev_mem_iff _ _).2 trivial) (by rw [← cii_symbol_ev]; exact (cii_ev_mem_iff _ _).2 hw)
  obtain ⟨a,_,b,_,hgab⟩ := (cii_ideal_parts _ _).1 hg
  obtain ⟨u,hu,v,_,hfab⟩ := (cii_ideal_parts _ _).1 hf
  have he : g = ciiEv a + Complex.I • ciiEv b := by funext v; apply Complex.ext <;> simp [hgab,ciiEv]
  refine ⟨a,?_⟩; suffices hh : w - wedge1 (Pi.single (j,0) 1) a = u by rwa [hh]
  ext x; have hh := congrArg Complex.re (hfab x); rw [he,map_add,map_smul,← cii_symbol_ev,← cii_symbol_ev] at hh
  simpa [ciiEv] using hh
theorem cii_quadratic_exact_transfer (j : Fin q) : (ciiClosedLift j 1 ((ciiColorSpan q).map (ciiUncurry q)) (ciiCubicIdeal q) → ExactAt2 (K_CII1 q) (Pi.single (j,0) 1)) ∧ (ciiClosedLift j 2 (ciiCubicIdeal q) (ciiQuarticIdeal q) → ExactAt3 (K_CII1 q) (Pi.single (j,0) 1)) := by
  obtain ⟨h3,h4⟩ := cii_quadratic_products q
  constructor
  · rw [← h3,← cii_quadratic_uncurry]; exact fun h => cii_lift_real j (K_CII1 q) (I3 (K_CII1 q)) h
  · rw [← h3,← h4]; exact fun h => cii_lift_real j (I3 (K_CII1 q)) (I4 (K_CII1 q)) h
end CartanClassicalInstantonSymbols
