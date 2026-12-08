import Lemmas.DerivSparseBasis
namespace E6InstantonComplex
abbrev DPair := Fin 27 × Fin 27
noncomputable def derivGen (p : DPair) := f4DerivForm (basisA p.1) (basisA p.2)
def derivPick (i : Fin 52) : DPair := if h : i.val < 24 then (if i.val<8 then 1 else if i.val<16 then 2 else 0,⟨3+i.val,by omega⟩) else
  (![3,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,7,7,7,8,8,9] (⟨i.val-24,by omega⟩ : Fin 28), ![4,5,6,7,8,9,10,5,6,7,8,9,10,6,7,8,9,10,7,8,9,10,8,9,10,9,10,10] (⟨i.val-24,by omega⟩ : Fin 28))
private lemma pick_lt : ∀ i, (derivPick i).1 < (derivPick i).2 := by decide +kernel
def derivPivotTuple (i : Fin 52) : IncTuple 2 := ⟨![realIdx (derivPick i).1,realIdx (derivPick i).2],Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; exact pick_lt i⟩
noncomputable def derivPivot (i : Fin 52) : Form 2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (derivPivotTuple i)).toLinearMap
noncomputable def derivDiag (i : Fin 52) : ℝ := if i.val<24 then -(1/2) else -1
open DSp
/-- Pivot evaluation for every basis generator, not just the selected 52. -/
lemma derivPivot_eval (i : Fin 52) (j : DPair) : derivPivot i (derivGen j) = scale j.1 * scale j.2 * scale (derivPick i).1 * scale (derivPick i).2 / 8 * (entry j.1 j.2 (derivPick i).1 (derivPick i).2 : ℝ) := by
  change jinner (jderiv _ _ (reAlbert (eVec (realIdx (derivPick i).1)))) (reAlbert (eVec (realIdx (derivPick i).2))) + jinner (jderiv _ _ (imAlbert (eVec (realIdx (derivPick i).1)))) (imAlbert (eVec (realIdx (derivPick i).2))) = _
  simp only [re_realIdx,im_zero (realIdx (derivPick i).2) (derivPick i).2.isLt,jinner_zero_right,add_zero,eval_basis]
private theorem pick_diag : ∀ i, ((derivPick i).1.val<3 ↔ i.val<24) ∧ ¬(derivPick i).2.val<3 := by decide +kernel
private def minorNum (i j : Fin 52) := entry (derivPick j).1 (derivPick j).2 (derivPick i).1 (derivPick i).2
set_option maxHeartbeats 6000000 in
private theorem minorCert : ∀ i j : Fin 52, minorNum i j = if i=j then (if i.val<24 then -2 else -8) else 0 := by
  intro i; fin_cases i <;> decide +kernel
theorem derivMinor : ∀ i j, derivPivot i (derivGen (derivPick j)) = if i=j then derivDiag i else 0 := by
  intro i j
  rw [derivPivot_eval,show entry _ _ _ _ = _ from minorCert i j]
  by_cases hij : i=j
  · subst j; simp only [derivDiag,scale,(pick_diag i).1,ite_eq_right (pick_diag i).2]; split_ifs <;> norm_num [Real.mul_self_sqrt]
  · simp [hij]
end E6InstantonComplex
