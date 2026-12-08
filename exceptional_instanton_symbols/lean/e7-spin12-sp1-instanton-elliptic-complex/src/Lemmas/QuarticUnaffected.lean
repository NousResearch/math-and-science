import Lemmas.QuarticOrbitFactorization
namespace E7Spin12Sp1InstantonComplex
attribute [local irreducible] qBlock qKey
theorem deletion_disjoint_weight (w : Weight) (h : ∀ t : IncTuple 4, (∃ j, t.val j = 0) → quartic_row_wt t ≠ w) : qBlock true w = qBlock false w := by
  have he (p : QIx) (hp : srcWt p = w) : qCol true p = qCol false p := by
    funext t
    change (if ∃ j, t.val j = 0 then 0 else qCol false p t) = qCol false p t
    split <;> rename_i hh
    · by_contra hn; exact h t hh ((quartic_column_weight false p t (Ne.symm hn)).trans hp)
    · rfl
  unfold qBlock; congr 1; ext v; constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,(he p hp).symm⟩
  · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,he p hp⟩
private lemma wt_ge_neg_one (i : Fin 64) (u : Fin 7) : -1 ≤ vecWt i u := by unfold vecWt paritySign; split <;> split <;> decide
private lemma wt_zero_one (u : Fin 7) : vecWt 0 u = 1 := by revert u; decide +kernel
private lemma no_extreme (w : Weight) (u : Fin 7) (h : w u < -2) : ∀ t : IncTuple 4, (∃ j, t.val j = 0) → quartic_row_wt t ≠ w := by
  rintro t ⟨j,hj⟩ he
  have H := congrFun he u
  change (∑ l, vecWt (t.val l) u) = w u at H
  rw [Fin.sum_univ_succAbove _ j,hj,wt_zero_one] at H
  have hsum : ∑ l : Fin 3, (-1 : ℤ) ≤ ∑ l : Fin 3, vecWt (t.val (j.succAbove l)) u := Finset.sum_le_sum (fun _ _ => wt_ge_neg_one _ _)
  norm_num at hsum; omega
theorem deletion_extreme_rank (w : Weight) (u : Fin 7) (h : w u < -2) : Module.finrank ℂ (qBlock true w) = Module.finrank ℂ (qBlock false (repWt false (qKey false w))) := by
  rw [deletion_disjoint_weight w (no_extreme w u h)]; exact (QuarticWeyl.full_key_rank w).symm
end E7Spin12Sp1InstantonComplex
