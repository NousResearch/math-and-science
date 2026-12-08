import Lemmas.SymbolDefinitions
open Equiv Equiv.Perm AlternatingMap
namespace CartanClassicalInstantonSymbols
private abbrev A := Fin 1 ⊕ Fin 1
private abbrev Q := ModSumCongr (Fin 1) (Fin 1)
private abbrev l : A := .inl 0
private abbrev r : A := .inr 0
private abbrev qid : Q := Quotient.mk'' (1 : Perm A)
private abbrev qsw : Q := Quotient.mk'' (swap l r)
private theorem qne : qid ≠ qsw := by
  intro h
  have hh : (1 : Perm A)⁻¹ * swap l r ∈ (sumCongrHom (Fin 1) (Fin 1)).range := QuotientGroup.eq.mp h
  obtain ⟨p,hp⟩ := hh
  have hp1 : p = 1 := Subsingleton.elim _ _
  rw [hp1, map_one, inv_one, one_mul] at hp
  have he := DFunLike.congr_fun hp l
  simpa [l,r] using he
private theorem pairUniv : (Finset.univ : Finset Q) = {qid, qsw} := by
  ext q
  refine Quotient.inductionOn' q ?_
  intro σ
  have hc : ∀ s : Perm A, s = 1 ∨ s = swap l r := by decide
  rcases hc σ with h | h <;> subst σ <;> simp [qid,qsw]
theorem wedge_pair_apply {ι : Type*} [Fintype ι] (ξ η : ι → ℝ) (v : Fin 2 → ι → ℝ) :
    wedge1 ξ (covec η) v = dotProduct ξ (v 0) * dotProduct η (v 1) - dotProduct ξ (v 1) * dotProduct η (v 0) := by
  change (TensorProduct.lid ℝ ℝ) (((domCoprod (covec ξ) (covec η)).domDomCongr (sumEquivSucc 1)) v) = _
  rw [AlternatingMap.domDomCongr_apply, AlternatingMap.domCoprod_apply, pairUniv, Finset.sum_pair qne]
  simp [qid,qsw,domCoprod.summand_mk'', Equiv.Perm.sign_swap (show l ≠ r by decide), Units.smul_def, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, covec_apply, sumEquivSucc, l,r, sub_eq_add_neg]
end CartanClassicalInstantonSymbols
