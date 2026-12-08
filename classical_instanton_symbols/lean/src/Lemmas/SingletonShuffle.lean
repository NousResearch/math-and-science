import Lemmas.SymbolDefinitions
open Equiv Equiv.Perm AlternatingMap
namespace CartanClassicalInstantonSymbols
private abbrev RepA (k : ℕ) := Fin 1 ⊕ Fin k
private def rot {k : ℕ} (j : Fin (k+1)) : Perm (RepA k) := (sumEquivSucc k).symm.permCongr j.cycleRange⁻¹
private lemma rotL {k} (j : Fin (k+1)) : sumEquivSucc k (rot j (.inl 0)) = j := by
  simp [rot, permCongr_apply, show sumEquivSucc k (.inl 0) = 0 from rfl, Fin.cycleRange_symm_zero, Perm.inv_def]
private lemma rotR {k} (j : Fin (k+1)) (i : Fin k) : sumEquivSucc k (rot j (.inr i)) = j.succAbove i := by
  simp [rot, permCongr_apply, show sumEquivSucc k (.inr i) = i.succ from rfl, Fin.cycleRange_symm_succ, Perm.inv_def]
private lemma coset_iff {k} (s t : Perm (RepA k)) : (QuotientGroup.mk s : ModSumCongr (Fin 1) (Fin k)) = QuotientGroup.mk t ↔ s (.inl 0) = t (.inl 0) := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨p,hp⟩
    have he := DFunLike.congr_fun hp (Sum.inl (0 : Fin 1))
    have hp0 : p.1 0 = 0 := Subsingleton.elim _ _
    simpa [sumCongrHom_apply, hp0, mul_apply, Perm.inv_def, eq_symm_apply] using he
  · intro h
    apply mem_sumCongrHom_range_of_perm_mapsTo_inl
    rintro _ ⟨a,rfl⟩
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    refine ⟨0, ?_⟩
    simp [mul_apply, Perm.inv_def, ← h]
private noncomputable def insEquiv (k : ℕ) : Fin (k+1) ≃ ModSumCongr (Fin 1) (Fin k) := Equiv.ofBijective (fun j => QuotientGroup.mk (rot j)) (by
  constructor
  · intro i j h
    simpa [rotL] using congrArg (sumEquivSucc k) ((coset_iff (rot i) (rot j)).mp h)
  · intro x
    refine QuotientGroup.induction_on x ?_
    intro σ
    refine ⟨sumEquivSucc k (σ (.inl 0)), (coset_iff _ _).mpr ?_⟩
    apply (sumEquivSucc k).injective
    exact rotL _)
theorem wedge_insert_apply {ι : Type*} [Fintype ι] {k : ℕ} (ξ : ι → ℝ) (ω : Alt ι k) (v : Fin (k+1) → ι → ℝ) : wedge1 ξ ω v = ∑ j : Fin (k+1), (-1:ℝ)^j.val * dotProduct ξ (v j) * ω (v ∘ j.succAbove) := by
  classical
  change (TensorProduct.lid ℝ ℝ) (((domCoprod (covec ξ) ω).domDomCongr (sumEquivSucc k)) v) = _
  rw [AlternatingMap.domDomCongr_apply, AlternatingMap.domCoprod_apply, ← (insEquiv k).sum_comp (domCoprod.summand (covec ξ) ω)]
  simp only [sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (TensorProduct.lid ℝ ℝ) (domCoprod.summand (covec ξ) ω (Quotient.mk'' (rot j)) _) = _
  rw [domCoprod.summand_mk'']
  have hs : sign (rot j) = (-1)^j.val := by rw [rot, sign_permCongr, sign_inv, Fin.sign_cycleRange]
  rcases Nat.even_or_odd j.val with h | h <;>
    simp [hs, h.neg_one_pow, Units.smul_def, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, covec_apply, Function.comp_def, rotL, rotR]
end CartanClassicalInstantonSymbols
