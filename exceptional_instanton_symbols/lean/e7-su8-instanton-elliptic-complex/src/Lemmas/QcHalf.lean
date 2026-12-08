import Lemmas.QcFullKey
namespace E7Su8InstantonComplex
def qcHalfP (p q : Equiv.Perm (Fin 4)) : Fin 8 → Fin 8 := Fin.append ((Fin.castAdd 4) ∘ p) ((Fin.natAdd 4) ∘ q)
def qcFW (w : QcWeight) : Fin 4 → ℤ := w ∘ Fin.castAdd 4
def qcLW (w : QcWeight) : Fin 4 → ℤ := w ∘ Fin.natAdd 4
theorem qc_half_key (w : QcWeight) : qcRep (qcKey true w) = w ∘ qcHalfP (Tuple.sort (qcFW w)) (Tuple.sort (qcLW w)) := by
  have h : List.ofFn w = List.ofFn (qcFW w) ++ List.ofFn (qcLW w) := @List.ofFn_add _ 4 4 w
  have hk : qcKey true w = List.ofFn (qcFW w ∘ Tuple.sort (qcFW w)) ++ List.ofFn (qcLW w ∘ Tuple.sort (qcLW w)) := by
    change ((List.ofFn w).take 4).mergeSort ++ ((List.ofFn w).drop 4).mergeSort = _; rw [h,←qc_sorted_rep,←qc_sorted_rep]; congr 2 <;> simp
  funext i; rw [qcRep,hk]; refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i
  · intro j; rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left (by simp),List.getElem_ofFn]; change _ = w (Fin.append _ _ (Fin.castAdd 4 j)); rw [Fin.append_left]; rfl
  · intro j; rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_right (by simp),List.getElem_ofFn]; change _ = w (Fin.append _ _ (Fin.natAdd 4 j)); rw [Fin.append_right]; apply congrArg (qcLW w ∘ Tuple.sort (qcLW w)); apply Fin.ext; simp
end E7Su8InstantonComplex
