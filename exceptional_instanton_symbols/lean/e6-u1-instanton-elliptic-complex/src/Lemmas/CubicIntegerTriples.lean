import Lemmas.CubicIntegerRows
namespace E6InstantonComplex
open DSp
def rcInt3 (j : RCColumn) (t : IncTuple 3) : ℤ :=
   (if t.1 0 = j.2 then rcInt2 j.1 (t.1 1) (t.1 2) else 0) - (if t.1 1 = j.2 then rcInt2 j.1 (t.1 0) (t.1 2) else 0) + (if t.1 2 = j.2 then rcInt2 j.1 (t.1 0) (t.1 1) else 0)
noncomputable def axisScale (i : Fin 54) := scale (rcReal i)
private lemma scale_ne (i : Fin 54) : axisScale i ≠ 0 := dScale_ne _
noncomputable def rowScale (t : IncTuple 3) : ℝ := (axisScale (t.1 0) * axisScale (t.1 1) * axisScale (t.1 2))⁻¹
noncomputable def colScale (j : RCColumn) : ℝ := rcFactor j.1 / axisScale j.2
lemma colScale_ne (j : RCColumn) : colScale j ≠ 0 := by
  apply div_ne_zero _ (scale_ne _); cases j.1 with
  | inl i => exact div_ne_zero (mul_ne_zero (dScale_ne _) (dScale_ne _)) (by norm_num)
  | inr i => exact (by norm_num : (1/4:ℝ) ≠ 0)
private lemma wedge_formula (j : RCColumn) (t : IncTuple 3) : rcWedge j t = (if t.1 0 = j.2 then axisScale (t.1 1) * axisScale (t.1 2) * rcFactor j.1 * (rcInt2 j.1 (t.1 1) (t.1 2) : ℝ) else 0) - (if t.1 1 = j.2 then axisScale (t.1 0) * axisScale (t.1 2) * rcFactor j.1 * (rcInt2 j.1 (t.1 0) (t.1 2) : ℝ) else 0) + (if t.1 2 = j.2 then axisScale (t.1 0) * axisScale (t.1 1) * rcFactor j.1 * (rcInt2 j.1 (t.1 0) (t.1 1) : ℝ) else 0) := by
  change (∑ k : Fin 3, ((-1:ℝ)^k.val) * eVec j.2 (t.1 k) * rcGen j.1 ⟨t.1 ∘ k.succAbove,t.2.comp (Fin.strictMono_succAbove _)⟩) = _
  rw [Fin.sum_univ_three]; simp only [rcPair]
  change (-1:ℝ)^0 * eVec _ _ * _ + (-1:ℝ)^1 * eVec _ _ * _ + (-1:ℝ)^2 * eVec _ _ * _ = _
  simp [eVec,ite_mul,mul_ite,axisScale,sub_eq_add_neg,Fin.succAbove]; split_ifs <;> simp_all
/-- Exact row and column scaling of every frozen cubic generator. -/
theorem rcTriple (j : RCColumn) (t : IncTuple 3) : rowScale t * rcWedge j t = (rcInt3 j t : ℝ) * colScale j := by
  rw [wedge_formula]; unfold rowScale rcInt3 colScale
  split_ifs <;> push_cast <;> simp_all only [sub_zero,add_zero,zero_add,zero_sub,mul_zero,zero_mul] <;> field_simp [scale_ne]
end E6InstantonComplex
