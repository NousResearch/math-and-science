import Lemmas.CIIEvaluationRange
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {k : ℕ} {E : Type*}
lemma cii_joint_perm (p : Equiv.Perm (Fin k)) (c : Fin k → Bool) (x : Fin k → E) : wedgeWord (c ∘ p) (x ∘ p) = sgn p • wedgeWord c x := by
  induction p using adjacent_induction generalizing c x with
  | one => simp
  | mul p r hp hr => change wedgeWord ((c ∘ p) ∘ r) ((x ∘ p) ∘ r) = _; rw [hr,hp,sgn_mul,smul_smul,mul_comm]
  | adj p hp => rw [wedgeWord_swap _ _ _ hp,hp.sign,neg_one_smul]
private lemma sameSwap {T : Type*} (f : Fin k → T) (i j : Fin k) (hf : f i = f j) : f ∘ Equiv.swap i j = f := by funext l; by_cases a : l=i; subst l; simpa using hf.symm; by_cases b : l=j; subst l; simpa using hf; simp [Equiv.swap_apply_of_ne_of_ne a b]
lemma cii_joint_repeat (c : Fin k → Bool) (x : Fin k → E) (i j : Fin k) (h : i ≠ j) (hc : c i = c j) (hx : x i = x j) : wedgeWord c x = 0 := by
  have H := cii_joint_perm (Equiv.swap i j) c x; rw [sameSwap c i j hc,sameSwap x i j hx,sgn_swap h,neg_one_smul] at H
  have h2 : (2 : ℂ) • wedgeWord c x = 0 := by rw [two_smul,←neg_eq_iff_add_eq_zero]; exact H.symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
theorem cii_word_rank {n : ℕ} (e : Fin n ≃ Bool × E) : Module.finrank ℂ (ExteriorWords k E) ≤ Nat.card (Fin k ↪o Fin n) := by
  classical
  let _ := Fintype.ofFinite (Fin k ↪o Fin n)
  let W (a : Fin k ↪o Fin n) := wedgeWord (fun i => (e (a i)).1) (fun i => (e (a i)).2)
  rw [Nat.card_eq_fintype_card]
  apply finrank_le_of_span_eq_top (v := W)
  let S := Submodule.span ℂ (Set.range W)
  have H (c : Fin k → Bool) (x : Fin k → E) : wedgeWord c x ∈ S := by
    let y := fun i => e.symm (c i,x i)
    by_cases h : Function.Injective y
    · let p := Tuple.sort y
      have hm : wedgeWord (c ∘ p) (x ∘ p) ∈ S := by
        have hh : W (sortedEmb y h) = wedgeWord (c ∘ p) (x ∘ p) := by dsimp [W,sortedEmb,p,y]; simp [Function.comp_def]
        exact Submodule.subset_span ⟨_,hh⟩
      rw [cii_joint_perm] at hm
      have hsg : sgn p ≠ 0 := by have H := sgn_mul p p⁻¹; rw [mul_inv_cancel,sgn_one,sgn_inv] at H; intro hz; simp [hz] at H
      exact (S.smul_mem_iff hsg).mp hm
    · obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp h
      have eq : (c i,x i) = (c j,x j) := e.symm.injective hij
      rw [cii_joint_repeat c x i j hn (congrArg Prod.fst eq) (congrArg Prod.snd eq)]; exact S.zero_mem
  apply top_unique; intro z hz; clear hz; obtain ⟨w,rfl⟩ := (signs k E).mkQ_surjective z
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | single a b =>
    obtain ⟨c,x⟩ := a
    have he : Finsupp.single (c,x) b = b • letter c x := by simp [letter,Finsupp.smul_single]
    rw [he,map_smul]; exact S.smul_mem _ (H c x)
end CartanClassicalInstantonSymbols
