import Mathlib
open Finset
namespace SRSegre
variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
theorem skewFrame (v w : I → J → F) (hv : LinearIndependent F v) (h : ∀ x y, ∑ i, (v i x * w i y + w i x * v i y) = 0) : ∃ A : I → I → F, (∀ a b, A a b = -A b a) ∧ ∀ a x, w a x = ∑ b, A a b * v b x := by
  let T := Fintype.linearCombination F v
  have hk : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz; ext b
    exact (Fintype.linearIndependent_iff.mp hv z hz b)
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective hk
  let d (a : I) := (LinearMap.proj a : (I → F) →ₗ[F] F).comp L
  have hd (a b : I) : d a (v b) = if b=a then 1 else 0 := by
    have e := LinearMap.congr_fun hL (Pi.single b 1)
    have et : T (Pi.single b 1) = v b := by simp [T,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
    change L (T (Pi.single b 1)) = Pi.single b 1 at e
    rw [et] at e
    change L (v b) a = _; rw [e]; simp [Pi.single_apply,eq_comm]
  let A (a b : I) := -d a (w b)
  have hh (x : J) : (∑ i, (v i x • w i + w i x • v i)) = 0 := by
    ext y; simpa [Finset.sum_apply] using h x y
  have form (a : I) (x : J) : w a x = ∑ b, A a b * v b x := by
    have e := congrArg (d a) (hh x)
    simp only [map_sum,map_add,map_smul,smul_eq_mul,hd,map_zero,sum_add_distrib] at e
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at e
    simpa [A,mul_comm] using (show w a x = -(∑ i, v i x * d a (w i)) by linear_combination e)
  refine ⟨A, ?_,form⟩
  intro a b
  have ef : w a = ∑ k, A a k • v k := by ext x; simpa [Finset.sum_apply] using form a x
  have e := congrArg (d b) ef
  simp only [map_sum,map_smul,smul_eq_mul,hd,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at e
  change A a b = -(-d b (w a)); simpa using e.symm
end SRSegre
