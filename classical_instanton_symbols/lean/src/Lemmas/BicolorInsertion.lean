import Lemmas.BicolorExteriorKernel
namespace CartanClassicalInstantonSymbols.Bicolor
variable {k : ℕ} {E : Type*} [LinearOrder E]
private def nzEquiv (k : ℕ) : Fin k ≃ {i : Fin (k+1) // i ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun i := i.val.pred i.property
  left_inv i := by simp
  right_inv i := by ext; simp
private def extend (p : Equiv.Perm (Fin k)) := p.extendDomain (nzEquiv k)
private lemma extend_sign (p : Equiv.Perm (Fin k)) : sgn (extend p) = sgn p := by simp [extend, sgn, Equiv.Perm.sign_extendDomain]
private lemma cons_extend {T : Type*} (e : T) (x : Fin k → T) (p : Equiv.Perm (Fin k)) :
  Fin.cons e x ∘ extend p = Fin.cons e (x ∘ p) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp [extend, Equiv.Perm.extendDomain_apply_not_subtype]
  · have hh : extend p j.succ = (p j).succ := p.extendDomain_apply_image (nzEquiv k) j
    simp [hh]

def advance (b : Bool) (a : Fin (k+1)) : Fin (k+2) := if b then a.succ else a.castSucc
@[simp] theorem count_cons (b : Bool) (c : Fin k → Bool) : count (Fin.cons b c) = advance b (count c) := by
  apply Fin.ext
  have H {n : ℕ} (d : Fin n → Bool) : (count d).val = ∑ i, if d i = true then 1 else 0 := by
    change Fintype.card {i // d i = true} = _; rw [Fintype.card_subtype, Finset.card_filter]
  cases b <;> simp only [advance, Bool.false_eq_true, ite_false, ite_true, Fin.val_castSucc, Fin.val_succ, H, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] <;> simp [Nat.add_comm]

noncomputable def insert (b : Bool) (e : E) : Model k E →ₗ[ℂ] Model (k+1) E :=
  Finsupp.linearCombination ℂ (fun z : Key k E => normal (advance b z.1) (Fin.cons e z.2))

theorem normal_cons_perm (a : Fin (k+2)) (e : E) (x : Fin k → E) (p : Equiv.Perm (Fin k)) :
    normal a (Fin.cons e (x ∘ p)) = sgn p • normal a (Fin.cons e x) := by
  rw [← cons_extend, bicolor_normal_perm, extend_sign]

theorem insert_normal (b : Bool) (e : E) (a : Fin (k+1)) (x : Fin k → E) :
    insert b e (normal a x) = normal (advance b a) (Fin.cons e x) := by
  classical
  by_cases hx : Function.Injective x
  · rw [normal, dite_eq_left hx, map_smul]
    simp only [insert, Finsupp.linearCombination_single, one_smul]
    change sgn (Tuple.sort x) • normal (advance b a) (Fin.cons e (x ∘ Tuple.sort x)) = _
    rw [normal_cons_perm, smul_smul]
    have he := sgn_mul ((Tuple.sort x)⁻¹) (Tuple.sort x)
    simp only [inv_mul_cancel, sgn_one, sgn_inv] at he
    rw [← he, one_smul]
  · have hh : ¬Function.Injective (Fin.cons e x) := by
      intro h; apply hx; intro i j hij
      exact Fin.succ_injective _ (@h i.succ j.succ (by simpa only [Fin.cons_succ] using hij))
    simp [normal, hx, hh]

noncomputable def prepend (b : Bool) (e : E) : Free k E →ₗ[ℂ] Free (k+1) E :=
  Finsupp.linearCombination ℂ (fun w : Word k E => letter (Fin.cons b w.1) (Fin.cons e w.2))

end CartanClassicalInstantonSymbols.Bicolor
namespace CartanClassicalInstantonSymbols
open Bicolor in
theorem bicolor_insert_commutes {k : ℕ} {E : Type*} [LinearOrder E] (b : Bool) (e : E) :
    (straighten (k+1) E).comp (prepend b e) = (insert b e).comp (straighten k E) := by
  apply Finsupp.lhom_ext; rintro ⟨c,x⟩ v
  simp [prepend, straighten, Finsupp.linearCombination_single, letter, insert_normal]
end CartanClassicalInstantonSymbols
