import Lemmas.DerivMetricPivot
namespace E6InstantonComplex
noncomputable section
abbrev DIndex := Fin 27
def dFourEntry (p : DPair) (r s : DIndex) := 4 * dReadL r (rawDOper p (rawDUnit s))
def dIntWeight (i : Fin 52) : ℤ := if i.val<24 then -4 else -1
lemma dDiag_normalization (i : Fin 52) : (dPairScale (derivPick i))^2 / derivDiag i = (dIntWeight i : ℝ) := by
  have p := picked_high i
  have hs : ∀ i : Fin 52, (if i.val<24 then (derivPick i).1.val<3 else 3 ≤ (derivPick i).1.val) := by decide +kernel
  specialize hs i
  by_cases h : i.val<24
  · simp [h] at hs
    simp [dPairScale,dScale,derivDiag,dIntWeight,h,hs,Nat.not_lt_of_ge p,Real.sq_sqrt]
    norm_num
  · simp [h] at hs
    simp [dPairScale,dScale,derivDiag,dIntWeight,h,Nat.not_lt_of_ge hs,Nat.not_lt_of_ge p]
lemma d_pivot_gen (i : Fin 52) (p : DPair) : derivPivot i (derivGen p) = (dPairScale p * dPairScale (derivPick i)) * (dFourEntry p (derivPick i).2 (derivPick i).1 / 4) := by
  rw [derivGen_from_oper,map_smul,dOperForm_pivot]; simp only [smul_eq_mul,dFourEntry]; ring
lemma dOper_ext {T U : Module.End ℝ AC} (h : ∀ r s, dReadL r (T (rawDUnit s)) = dReadL r (U (rawDUnit s))) : T = U := by
  apply LinearMap.ext; intro v
  obtain ⟨a,ha⟩ := singletons_spanA v
  rw [ha,map_sum,map_sum]; apply Finset.sum_congr rfl; intro i _
  simp only [basisA_scaled,map_smul]; rw [dRead_ext (fun r => h r i)]
theorem derivReconstruct_of_raw (p : DPair) (h : ∀ r s, 4 * dFourEntry p r s = ∑ i : Fin 52, ((dIntWeight i : ℝ) * dFourEntry p (derivPick i).2 (derivPick i).1) * dFourEntry (derivPick i) r s) : derivGen p = ∑ i, (derivPivot i (derivGen p) / derivDiag i) • derivGen (derivPick i) := by
  let w (i : Fin 52) : ℝ := (dIntWeight i : ℝ) * dFourEntry p (derivPick i).2 (derivPick i).1 / 4
  have ho : rawDOper p = ∑ i, w i • rawDOper (derivPick i) := by
    apply dOper_ext; intro r s
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
    have he := h r s
    apply (mul_right_inj' (show (16:ℝ) ≠ 0 by norm_num)).mp
    rw [Finset.mul_sum]
    calc 16 * dReadL r (rawDOper p (rawDUnit s)) = 4 * dFourEntry p r s := by unfold dFourEntry; ring
         _ = _ := he
         _ = _ := by apply Finset.sum_congr rfl; intro i _; unfold w dFourEntry; ring
  have hw (i : Fin 52) : dPairScale p * w i = (derivPivot i (derivGen p) / derivDiag i) * dPairScale (derivPick i) := by
    unfold w; rw [d_pivot_gen,←dDiag_normalization]; ring
  calc derivGen p = dPairScale p • dOperForm (rawDOper p) := derivGen_from_oper p
       _ = ∑ i, (dPairScale p * w i) • dOperForm (rawDOper (derivPick i)) := by rw [ho,map_sum,Finset.smul_sum]; simp only [map_smul,smul_smul]
       _ = _ := by apply Finset.sum_congr rfl; intro i _; rw [hw,derivGen_from_oper (derivPick i),smul_smul]

theorem derivReconstruct_of_int (M : DPair → DIndex → DIndex → ℤ) (hm : ∀ p r s, dFourEntry p r s = (M p r s : ℝ)) (p : DPair) (h : ∀ r s, 4 * M p r s = ∑ i : Fin 52, dIntWeight i * M p (derivPick i).2 (derivPick i).1 * M (derivPick i) r s) : derivGen p = ∑ i, (derivPivot i (derivGen p) / derivDiag i) • derivGen (derivPick i) := by
  apply derivReconstruct_of_raw; intro r s; simp only [hm]; exact_mod_cast h r s
end
end E6InstantonComplex
