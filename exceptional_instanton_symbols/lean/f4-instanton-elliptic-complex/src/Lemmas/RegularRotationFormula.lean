import Lemmas.CompactAlbertOrbit
import Lemmas.RegularRotationVelocity
namespace F4InstantonComplex
noncomputable section
abbrev coordV (i : Fin 26) : V →L[ℝ] ℝ := EuclideanSpace.proj i
def diffV (i : Fin 26) : V := if i.val < 10 then diagV (-1/2) (1/2) else if i.val < 18 then diagV (-1/2) (-1/2) else diagV 1 0
def diffCoeff (i : Fin 26) : V →L[ℝ] ℝ := if i.val < 10 then (-1/2 : ℝ) • coordV 0 + (Real.sqrt 3/2) • coordV 1 else if i.val < 18 then (-1/2 : ℝ) • coordV 0 - (Real.sqrt 3/2) • coordV 1 else coordV 0
def mixedSlot (i j : Fin 26) : Prop := 2 ≤ j.val ∧ (j.val-2)/8 ≠ (i.val-2)/8
private def diagUnitP (i : Fin 26) : Albert := if i.val < 10 then ⟨0,1,0,0,0,0⟩ else if i.val < 18 then ⟨0,0,1,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
def mixedColumn (i j : Fin 26) : V := 4 • (EX (jderiv (diagUnitP i) (toAlbert (eVec i)) (toAlbert (eVec j)))).2
noncomputable def rotationOperator (i : Fin 26) (z : ℝ) : OpV := by
  classical
  let d := diffV i; let u := eVec i; let l := diffCoeff i; let k := coordV i
  let c := (1-z^2)/(1+z^2); let v := 2*z/(1+z^2)
  exact ContinuousLinearMap.id ℝ V + (-8*z^2/(1+z^2)^2) • (l.smulRight d + k.smulRight u) + (2*z*(1-z^2)/(1+z^2)^2) • (l.smulRight ((-2 : ℝ) • u) + k.smulRight ((2 : ℝ) • d)) + ∑ j : Fin 26, if mixedSlot i j then (coordV j).smulRight ((c-1) • eVec j + v • mixedColumn i j) else 0
private theorem hcoord (i : Fin 26) (hi : 2 ≤ i.val) : coordV i regularH = 0 := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  change (regularH) i = 0; simp [regularH,diagV,eVec,h0,h1]
private theorem hgap (i : Fin 26) : -2 * diffCoeff i regularH = regularGap i := by
  have h0 : coordV 0 regularH = 1/2 := by change regularH 0 = _; simp [regularH,diagV,eVec]
  have h1 : coordV 1 regularH = Real.sqrt 3/2 := by change regularH 1 = _; simp [regularH,diagV,eVec]; ring
  unfold diffCoeff regularGap; split_ifs <;> try omega
  all_goals simp [h0,h1]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
private theorem hplane (i : Fin 26) : diffCoeff i regularH • diffV i = regularPlane i := by
  have e : diffCoeff i regularH = - regularGap i / 2 := by linarith [hgap i]
  rw [e]; unfold regularGap diffV regularPlane; split_ifs <;> try omega
  all_goals simp only [diagV,smul_add,smul_smul]; congr 1 <;> congr 1 <;> ring
theorem rotationOperator_regular (i : Fin 26) (hi : 2 ≤ i.val) (z : ℝ) : rotationOperator i z regularH = regularCurve i z := by
  classical
  simp only [rotationOperator, add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, sum_apply]
  have mix (j : Fin 26) : ((if mixedSlot i j then (coordV j).smulRight ((((1-z^2)/(1+z^2))-1) • eVec j + (2*z/(1+z^2)) • mixedColumn i j) else 0) : OpV) regularH = 0 := by
    split_ifs with h
    · simp [hcoord j h.1]
    · rfl
  simp only [mix, Finset.sum_const_zero, add_zero, hcoord i hi, zero_smul, hplane, smul_smul, mul_comm _ (-2 : ℝ), hgap, regularCurve, zero_mul]
end
end F4InstantonComplex
