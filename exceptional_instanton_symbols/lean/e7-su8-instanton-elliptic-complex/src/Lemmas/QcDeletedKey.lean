import Lemmas.QcHalf
import Lemmas.QcErSwap
namespace E7Su8InstantonComplex
private abbrev lft := @Fin.castAdd 4 4
private abbrev rgt := @Fin.natAdd 4 4
private theorem SL : ∀ a b j : Fin 4, Equiv.swap (lft a) (lft b) (lft j) = lft (Equiv.swap a b j) ∧ Equiv.swap (lft a) (lft b) (rgt j) = rgt j := by decide +kernel
private theorem SR : ∀ a b j : Fin 4, Equiv.swap (rgt a) (rgt b) (rgt j) = rgt (Equiv.swap a b j) ∧ Equiv.swap (rgt a) (rgt b) (lft j) = lft j := by decide +kernel
private theorem mleft (p q : Equiv.Perm (Fin 4)) (a b : Fin 4) : qcHalfP (p * Equiv.swap a b) q = qcHalfP p q ∘ Equiv.swap (lft a) (lft b) := by
  funext i; refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i
  · intro j; change Fin.append _ _ (lft j) = qcHalfP p q (Equiv.swap _ _ (lft j)); rw [(SL a b j).1]; simp only [qcHalfP,Fin.append_left,Function.comp_apply,Equiv.Perm.mul_apply]
  · intro j; change Fin.append _ _ (rgt j) = qcHalfP p q (Equiv.swap _ _ (rgt j)); rw [(SL a b j).2]; simp only [qcHalfP,Fin.append_right]
private theorem mright (p q : Equiv.Perm (Fin 4)) (a b : Fin 4) : qcHalfP p (q * Equiv.swap a b) = qcHalfP p q ∘ Equiv.swap (rgt a) (rgt b) := by
  funext i; refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i
  · intro j; change Fin.append _ _ (lft j) = qcHalfP p q (Equiv.swap _ _ (lft j)); rw [(SR a b j).2]; simp only [qcHalfP,Fin.append_left]
  · intro j; change Fin.append _ _ (rgt j) = qcHalfP p q (Equiv.swap _ _ (rgt j)); rw [(SR a b j).1]; simp only [qcHalfP,Fin.append_right,Function.comp_apply,Equiv.Perm.mul_apply]
private theorem halfperm (p q : Equiv.Perm (Fin 4)) (w : QcWeight) : qcER (w ∘ qcHalfP p q) 0 = qcER w 0 := by
  have hid : qcHalfP 1 1 = id := by funext i; refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i <;> intro j; exact Fin.append_left _ _ _; exact Fin.append_right _ _ _
  have R : qcER (w ∘ qcHalfP 1 q) 0 = qcER w 0 := by
    induction q using Equiv.Perm.swap_induction_on' with
    | one => rw [hid]; rfl
    | mul_swap p a b _ ih => rw [mright]; exact (qc_er_swap (rgt a) (rgt b) (by change 4+a.val<4 ↔ 4+b.val<4; omega) (w ∘ qcHalfP 1 p)).trans ih
  induction p using Equiv.Perm.swap_induction_on' with
  | one => exact R
  | mul_swap p a b _ ih => rw [mleft]; exact (qc_er_swap (lft a) (lft b) (by change a.val<4 ↔ b.val<4; simp) (w ∘ qcHalfP p q)).trans ih
theorem qc_deleted_key_rank (w : QcWeight) : Module.finrank ℂ (qcBlock true w) = Module.finrank ℂ (qcBlock true (qcRep (qcKey true w))) := by
  rw [qc_half_key,qc_erased_block,qc_erased_block]; exact (halfperm _ _ w).symm
theorem qc_rank_orbits (d : Bool) : Module.finrank ℂ (qcSpace d) = qcOrbitTotal d := by apply qc_orbit_formula; intro w _; cases d; exact qc_full_key_rank w; exact qc_deleted_key_rank w
end E7Su8InstantonComplex
