import Lemmas.CIIQuadraticColors
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
variable {q : ℕ}
noncomputable def ciiAx (k : Fin 4) : ℍ := ![(1:ℍ),⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩] k
lemma cii_swap_inverse (i j : Fin q) (r s : Fin 2) : let R := fun k => ciiReval (ciiPairR i j (ciiAx k)); ciiSwap (i,r) (j,s) = (!![R 2 - Complex.I • R 3, -R 0 + Complex.I • R 1; R 0 + Complex.I • R 1, R 2 + Complex.I • R 3] : Matrix (Fin 2) (Fin 2) (CiiQEval q)) r s := by
  fin_cases r <;> fin_cases s <;> funext x y <;> apply Complex.ext <;> simp [ciiPairR,ciiAx,ciiReval,ciiSwap,ciiColorMinor,ciiColor,ciiBlock,ciiG,Complex.mul_re,Complex.mul_im] <;> ring
lemma cii_omega_inverse : let L := fun k => (ciiReval (ciiSumL (ciiAx k)) : CiiQEval q); ciiOmega 0 0 = L 2 + Complex.I • L 3 ∧ ciiOmega 1 1 = L 2 - Complex.I • L 3 ∧ ciiOmega 0 1 + ciiOmega 1 0 = (-(2:ℂ)*Complex.I) • L 1 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> funext x y <;> simp only [ciiOmega,ciiSumL,ciiReval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib] <;> apply Finset.sum_congr rfl <;> intro i _ <;> apply Complex.ext <;> simp [ciiAx,ciiColorMinor,ciiColor,ciiBlock,ciiG,Complex.mul_re,Complex.mul_im] <;> ring
noncomputable def ciiLiteralSpan (q : ℕ) : Submodule ℂ (CiiQEval q) := Submodule.span ℂ {f | ∃ w ∈ K_CII1 q, f = ciiReval (fun x y => w ![x,y])}
noncomputable def ciiColorSpan (q : ℕ) : Submodule ℂ (CiiQEval q) := Submodule.span ℂ {f | (∃ u v, f = ciiSwap u v) ∨ f = ciiOmega 0 0 ∨ f = ciiOmega 0 1 + ciiOmega 1 0 ∨ f = ciiOmega 1 1}
lemma cii_native_mem_span (f : CiiInput q → CiiInput q → ℝ) (hf : ∃ w ∈ K_CII1 q, ∀ x y, w ![x,y] = f x y) : ciiReval f ∈ ciiLiteralSpan q := by
  obtain ⟨w,hw,h⟩ := hf; apply Submodule.subset_span; exact ⟨w,hw,by funext x y; simp [ciiReval,h]⟩
lemma cii_swap_mem_span (u v : Fin q × Fin 2) : ciiSwap u v ∈ ciiLiteralSpan q := by
  obtain ⟨i,r⟩ := u; obtain ⟨j,s⟩ := v
  have h (k : Fin 4) := cii_native_mem_span _ (cii_pair_native i j (ciiAx k))
  rw [cii_swap_inverse]; fin_cases r <;> fin_cases s <;> first | exact (ciiLiteralSpan q).sub_mem (h _) ((ciiLiteralSpan q).smul_mem _ (h _)) | exact (ciiLiteralSpan q).add_mem ((ciiLiteralSpan q).neg_mem (h _)) ((ciiLiteralSpan q).smul_mem _ (h _)) | exact (ciiLiteralSpan q).add_mem (h _) ((ciiLiteralSpan q).smul_mem _ (h _))
lemma cii_omegas_mem_span : (ciiOmega 0 0 ∈ ciiLiteralSpan q) ∧ (ciiOmega 0 1 + ciiOmega 1 0 ∈ ciiLiteralSpan q) ∧ (ciiOmega 1 1 ∈ ciiLiteralSpan q) := by
  have h (k : Fin 4) (hk : k ≠ 0) : ciiReval (ciiSumL (ciiAx k)) ∈ ciiLiteralSpan q := cii_native_mem_span _ (cii_left_native _ (by fin_cases k <;> simp_all [ciiAx]))
  obtain ⟨h0,h1,hm⟩ := cii_omega_inverse (q := q)
  rw [h0,h1,hm]; exact ⟨(ciiLiteralSpan q).add_mem (h _ (by decide)) ((ciiLiteralSpan q).smul_mem _ (h _ (by decide))), (ciiLiteralSpan q).smul_mem _ (h _ (by decide)),(ciiLiteralSpan q).sub_mem (h _ (by decide)) ((ciiLiteralSpan q).smul_mem _ (h _ (by decide)))⟩
lemma cii_right_mem_color (i j : Fin q) (b : ℍ) : ciiReval (ciiPairR i j b) ∈ ciiColorSpan q := by
  apply ((ciiColorSpan q).smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)).mp; rw [cii_right_formula]; apply Submodule.sum_mem; intro r _; apply Submodule.sum_mem; intro s _; apply Submodule.smul_mem; exact Submodule.subset_span (Or.inl ⟨_,_,rfl⟩)
lemma cii_left_mem_color (a : ℍ) (ha : star a = -a) : ciiReval (ciiSumL a) ∈ ciiColorSpan q := by
  apply ((ciiColorSpan q).smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)).mp; rw [cii_left_formula _ ha]; apply Submodule.add_mem; apply Submodule.add_mem
  · apply Submodule.smul_mem; exact Submodule.subset_span (Or.inr (Or.inl rfl))
  · apply Submodule.smul_mem; exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
  · apply Submodule.smul_mem; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
theorem cii_quadratic_span (q : ℕ) : ciiLiteralSpan q = ciiColorSpan q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩
    obtain ⟨a,B,ha,_,h⟩ := cii_quadratic_native w hw
    have he : ciiReval (fun x y => w ![x,y]) = ciiReval (ciiSumL a) + (2:ℂ)⁻¹ • (∑ j, ∑ i, ciiReval (ciiPairR i j (B i j))) := by
      funext x y; simp [ciiReval,h,Complex.ofReal_sum,div_eq_inv_mul]
    rw [he]; apply Submodule.add_mem (ciiColorSpan q) (cii_left_mem_color a ha); apply Submodule.smul_mem; apply Submodule.sum_mem; intro j _; apply Submodule.sum_mem; intro i _; exact cii_right_mem_color i j (B i j)
  · apply Submodule.span_le.mpr; rintro f (⟨u,v,rfl⟩|rfl|rfl|rfl)
    · exact cii_swap_mem_span _ _
    · exact cii_omegas_mem_span.1
    · exact cii_omegas_mem_span.2.1
    · exact cii_omegas_mem_span.2.2
end CartanClassicalInstantonSymbols
