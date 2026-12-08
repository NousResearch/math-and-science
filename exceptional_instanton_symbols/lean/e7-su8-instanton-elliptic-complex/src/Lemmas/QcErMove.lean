import Lemmas.QcFullKey
import Lemmas.QcInherit
namespace E7Su8InstantonComplex
private noncomputable def cut (w : QcWeight) (i : Fin 70) := (erase i).comp (qcProj w)
noncomputable def qcER (w : QcWeight) (i : Fin 70) := Module.finrank ℂ ((qcBlock false w).map (erase i))
private lemma cut_eval (w : QcWeight) (i : Fin 70) (a : CF 4) (t : IncTuple 4) : cut w i a t = if qcRow t=w ∧ ¬∃ j, t.val j=i then a t else 0 := by by_cases h : qcRow t=w <;> by_cases hi : ∃ j,t.val j=i <;> simp [cut,qcProj,erase,h,hi]
private def reorder (q : Bool) (t : IncTuple 4) := Tuple.sort (AxisMove q ∘ t.val)
private def sorted (q : Bool) (t : IncTuple 4) : IncTuple 4 := ⟨(AxisMove q ∘ t.val) ∘ reorder q t, (Tuple.monotone_sort _).strictMono_of_injective (((AxisMoveInj q).comp t.property.injective).comp (reorder q t).injective)⟩
private lemma mon (q : Bool) (a : CF 4) (t : IncTuple 4) : AxisPull (AxisLin q) 4 a t = (∏ j, (AxisSign q (t.val j) : ℂ)) • (Equiv.Perm.sign (reorder q t).symm • a (sorted q t)) := by
  rw [AxisPullApply]; simp_rw [AxisLinCb]; rw [AlternatingMap.map_smul_univ]; congr 1
  have h := (AxisCfAlt 4 a).map_perm (AxisCb ∘ (sorted q t).val) (reorder q t).symm
  rw [AxisCfApply] at h; convert h using 2; funext j; simp [sorted,reorder,Function.comp_def]
attribute [local irreducible] AxisLin AxisMove qcPerm8 qcVar
private lemma perm_cut (q : Bool) (w : QcWeight) (i : Fin 70) : (AxisPull (AxisLin q) 4).toLinearMap.comp (cut (w ∘ qcPerm8 q) (AxisMove q i)) = (cut w i).comp (AxisPull (AxisLin q) 4).toLinearMap := by
  apply LinearMap.ext; intro a; funext t; simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]; rw [mon q (cut (w ∘ qcPerm8 q) (AxisMove q i) a) t,cut_eval,cut_eval]
  have he : qcRow (sorted q t) = qcRow t ∘ qcPerm8 q := by
    funext u; change (∑ l, qcVar (AxisMove q (t.val (reorder q t l))) u) = _; simp_rw [qc_move_weight]; exact Equiv.sum_comp (reorder q t) (fun j => qcVar (t.val j) (qcPerm8 q u))
  have hw : qcRow (sorted q t) = w ∘ qcPerm8 q ↔ qcRow t = w := by
    rw [he]; constructor
    · intro he; funext u; obtain ⟨v,rfl⟩ := (qcPerm8 q).surjective u; exact congrFun he v
    · rintro h; rw [h]
  have hi : (∃ j, (sorted q t).val j = AxisMove q i) ↔ ∃ j,t.val j = i := by
    constructor
    · rintro ⟨j,h⟩; exact ⟨reorder q t j,AxisMoveInj q h⟩
    · rintro ⟨j,h⟩; obtain ⟨l,rfl⟩ := (reorder q t).surjective j; exact ⟨l,congrArg (AxisMove q) h⟩
  by_cases H : qcRow t = w ∧ ¬∃ j,t.val j=i
  · have H' := And.intro (hw.mpr H.1) (mt hi.mp H.2); rw [ite_eq_left H',ite_eq_left H]; exact (mon q a t).symm
  · have H' : ¬(qcRow (sorted q t) = w ∘ qcPerm8 q ∧ ¬∃ j, (sorted q t).val j=AxisMove q i) := fun h => H ⟨hw.mp h.1,mt hi.mpr h.2⟩; rw [ite_eq_right H',ite_eq_right H]; simp
theorem qc_er_generator (q : Bool) (w : QcWeight) (i : Fin 70) : qcER (w ∘ qcPerm8 q) (AxisMove q i) = qcER w i := by
  have eq (w : QcWeight) (j : Fin 70) : (qcBlock false w).map (erase j) = C4a.map (cut w j) := by rw [qc_block_project,←Submodule.map_comp]; rfl
  let E := AxisPull (AxisLin q) 4
  have m : (C4a.map (cut (w ∘ qcPerm8 q) (AxisMove q i))).map E.toLinearMap = C4a.map (cut w i) := by rw [←Submodule.map_comp,perm_cut,Submodule.map_comp,qc_full_preserve]
  unfold qcER; rw [eq,eq,←m]; exact (E.submoduleMap _).finrank_eq
end E7Su8InstantonComplex
