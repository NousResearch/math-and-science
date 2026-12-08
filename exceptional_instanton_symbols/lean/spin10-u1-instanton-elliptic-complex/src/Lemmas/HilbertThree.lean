import Lemmas.CubicGram
import Lemmas.CubicRelation
namespace Spin10InstantonComplex
private theorem cXcancel (x y : CSlot) : (x ^^^ y) ^^^ y = x := by apply Fin.ext; simp [cXv]
private theorem cOther (x y h k : CSlot) (hk : k ≠ h) : (((x ^^^ y) ^^^ h) ^^^ k) ≠ ((x ^^^ h) ^^^ k) ^^^ ((y ^^^ h) ^^^ k) := by
  simp only [ne_eq,Fin.ext_iff,cXv] at *
  intro H
  have K : (x.val ^^^ y.val) ^^^ (h.val ^^^ k.val) = (x.val ^^^ y.val) ^^^ 0 := by
    calc _ = (x.val ^^^ y.val ^^^ h.val ^^^ k.val) := by ac_rfl
         _ = _ := H
         _ = (x.val ^^^ y.val) ^^^ (h.val ^^^ h.val) ^^^ (k.val ^^^ k.val) := by ac_rfl
         _ = _ := by simp
  have T := Nat.xor_right_inj.mp K
  have V := congrArg (· ^^^ k.val) T
  exact hk (by simpa using V.symm)
private theorem cBlock (a : CSlot × RealGen → ℝ) (H : ∀ (x y z : CSlot), (∑ p : CSlot × RealGen, a p * (cVal p.1 (some p.2) x y z : ℝ)) = 0) (h x y : CSlot) : (∑ q : RealGen, a (h,q) * (cVal 0 (some q) x y (x ^^^ y) : ℝ)) = 0 := by
  have A := H (x ^^^ h) (y ^^^ h) ((x ^^^ y) ^^^ h)
  rw [Fintype.sum_prod_type] at A
  rw [Finset.sum_eq_single h] at A
  · simpa only [fun g => cVal_translate h g (x ^^^ h) (y ^^^ h) ((x ^^^ y) ^^^ h),cXcancel] using A
  · intro k _ hne; apply Finset.sum_eq_zero; intro q _
    rw [cVal_translate k,cVal_off _ _ _ _ (cOther _ _ _ _ hne)]; simp
  · simp
private theorem cFold {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℝ) (w : κ → ℤ) (M : κ → ι → ℤ) (H : ∀ i, ∑ j : ι, a j * (M i j : ℝ) = 0) : ∑ j : ι, a j * ((∑ i : κ, w i * M i j : ℤ) : ℝ) = 0 := by
  push_cast
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro i _
  simp_rw [show ∀ j, a j * ((w i : ℝ) * (M i j : ℝ)) = (w i : ℝ) * (a j * (M i j : ℝ)) by intro j; ring]
  rw [← Finset.mul_sum,H,mul_zero]
theorem cNormalized_independent : LinearIndependent ℝ (fun p : CSlot × RealGen => cNorm p.1 (some p.2)) := by
  rw [Fintype.linearIndependent_iff]; intro a A ⟨h,p⟩
  have G (k : RealGen) : ∑ j : RealGen, a (h,j) * (cExpected k j : ℝ) = 0 := by
    simp_rw [← cGram_eval]; unfold cGram
    apply cFold; intro b
    simpa [Fin.xor_comm b (cD (some k))] using cBlock a (cRelation a A) h (cD (some k)) b
  have D := cFold (fun j => a (h,j)) (cInv p) cExpected G
  simp_rw [cGram_inv] at D
  simpa [mul_ite] using D
set_option maxRecDepth 8192 in
theorem spin_three_ranks : Module.finrank ℝ W3_spin10 = 1440 ∧ Module.finrank ℝ W3 = 1440 := by
  let N := Submodule.span ℝ (Set.range fun p : CSlot × RealGen => cNorm p.1 (some p.2))
  have R : W3_spin10 = N := by
    rw [realThree_spans.1]; apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨⟨i,g⟩,rfl⟩
      let h := i ^^^ cD (some g)
      have H : cNorm h (some g) ∈ N := Submodule.subset_span ⟨(h,g),rfl⟩
      unfold cNorm at H
      have e : h ^^^ cD (some g) = i := by apply Fin.ext; simp [h,cXv]
      rw [e] at H
      apply (N.smul_mem_iff _).mp H
      exact_mod_cast (show cS (some g) h ≠ 0 by intro h0; have v := cS_sq (some g) h; simp [h0] at v)
    · apply Submodule.span_le.mpr; rintro _ ⟨⟨h,g⟩,rfl⟩
      apply Submodule.smul_mem _ _; exact Submodule.subset_span ⟨(_,g),rfl⟩
  have hn : Module.finrank ℝ N = 1440 := (finrank_span_eq_card cNormalized_independent).trans (by rw [Fintype.card_prod]; decide +kernel)
  rw [← cubic_absorption,R]; exact ⟨hn,hn⟩
end Spin10InstantonComplex
