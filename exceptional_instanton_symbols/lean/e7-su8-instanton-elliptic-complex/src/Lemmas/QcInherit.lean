import Lemmas.QcTransport
namespace E7Su8InstantonComplex
private theorem erase_proj (w : QcWeight) (a : CF 4) : erase 0 (qcProj w a) = qcProj w (erase 0 a) := by
  funext t; by_cases h : ∃ j,t.val j=0 <;> by_cases hw : qcRow t=w <;> simp [qcProj,erase,h,hw]
theorem qc_erased_block (w : QcWeight) : qcBlock true w = (qcBlock false w).map (erase 0) := by
  rw [qc_block_project,qc_block_project]; change (C4a.map (erase 0)).map (qcProj w) = (C4a.map (qcProj w)).map (erase 0)
  rw [←Submodule.map_comp,←Submodule.map_comp]; congr 1; apply LinearMap.ext; intro a; exact (erase_proj w a).symm
private theorem eq_if (w : QcWeight) (h : ∀ t : IncTuple 4, qcRow t=w → (∃ j, t.val j=0) → False) : qcBlock true w = qcBlock false w := by
  have he : (erase 0).comp (qcProj w) = qcProj w := by
    apply LinearMap.ext; intro a; funext t; by_cases hw : qcRow t=w
    · have hh : ¬∃ j, t.val j = 0 := h t hw; change (if ∃ j,t.val j=0 then 0 else _) = _; rw [ite_eq_right hh]
    · simp [qcProj,erase,hw]
  rw [qc_erased_block,qc_block_project,←Submodule.map_comp,he]
lemma qc_inherit_zero (w : QcWeight) (u : Fin 8) (hu : qcVar 0 u = 1) (hw : w u = 0) : qcBlock true w = qcBlock false w := by
  apply eq_if; intro t ht; rintro ⟨j,hj⟩; have ha := congrFun ht u; change (∑ l, qcVar (t.val l) u) = w u at ha
  have pos (i : Fin 70) : 0 ≤ qcVar i u := by unfold qcVar qcInc; split <;> norm_num
  have hh : qcVar (t.val j) u ≤ ∑ l, qcVar (t.val l) u := Finset.single_le_sum (f:=fun l => qcVar (t.val l) u) (fun l _ => pos _) (Finset.mem_univ _)
  rw [hj,hu,ha,hw] at hh; norm_num at hh
lemma qc_inherit_four (w : QcWeight) (u : Fin 8) (hu : qcVar 0 u = 0) (hw : w u = 4) : qcBlock true w = qcBlock false w := by
  apply eq_if; intro t ht; rintro ⟨j,hj⟩; have ha := congrFun ht u; change (∑ l : Fin 4, qcVar (t.val l) u) = w u at ha
  have le (i : Fin 70) : qcVar i u ≤ 1 := by unfold qcVar qcInc; split <;> norm_num
  have sum4 := Fin.sum_univ_succAbove (fun l : Fin 4 => qcVar (t.val l) u) j
  have hb : (∑ l : Fin 3, qcVar (t.val (j.succAbove l)) u) ≤ ∑ _ : Fin 3, (1:ℤ) := Finset.sum_le_sum (fun l _ => le _)
  rw [sum4,hj,hu,zero_add,hw] at ha
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hb; omega
theorem qc_inherit_extreme (w : QcWeight) (h : (∃ u, qcVar 0 u=1 ∧ w u=0) ∨ ∃ u, qcVar 0 u=0 ∧ w u=4) : qcBlock true w = qcBlock false w := by rcases h with ⟨u,hu,hw⟩|⟨u,hu,hw⟩; exact qc_inherit_zero w u hu hw; exact qc_inherit_four w u hu hw
end E7Su8InstantonComplex
