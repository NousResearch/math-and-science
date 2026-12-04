import Lemmas.CuspNormalizedBranchSeries
import Lemmas.CMHighOfPositive
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups PowerSeries.WithPiTopology
namespace V7
noncomputable section
local notation "Q" => Function.Periodic.qParam 1
private def cmE := PowerSeries.pentagonalSeries ℂ
private def cmP := Nat.Partition.genFun (fun _ _ => (1:ℂ))
private lemma cmPE : cmP * cmE = 1 := by
  have h := Nat.Partition.hasProd_genFun (fun _ _ => (1:ℂ))
  have he := (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℂ).hasProd
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow] at he
  have hp := h.mul he
  have hc : HasProd (fun _ : ℕ => (1:PowerSeries ℂ)) (cmP*cmE) := by
    apply hp.congr_fun
    intro i
    let v := (PowerSeries.X:PowerSeries ℂ)^(i+1)
    have hs : Summable (fun j:ℕ => v^(j+1)) := by simpa [v,pow_mul] using Nat.Partition.summable_genFun_term (fun _ _ => (1:ℂ)) i
    have ht := hs.tsum_mul_right v
    have hsum := hs.tsum_eq_zero_add
    simp only [one_smul,pow_mul]; change 1 = (1 + ∑' j:ℕ,v^(j+1))*(1-v)
    have hh : (∑' j:ℕ, v^(j+1))*v = ∑' j:ℕ, v^(j+1+1) := by rw [←ht]; simp [pow_succ]
    rw [show (1 + ∑' j:ℕ, v^(j+1))*(1-v)=1 + (∑' j:ℕ, v^(j+1)) - v - (∑' j:ℕ, v^(j+1))*v by ring,hh]
    simpa using (show 1=1+(∑' j:ℕ,v^(j+1))-v-(∑' j:ℕ,v^(j+1+1)) by linear_combination -hsum)
  exact hc.unique hasProd_one
private def cmA := PowerSeries.mk (fun n : ℕ => if n=0 then (1:ℂ) else 240 * (ArithmeticFunction.sigma 3 n : ℕ))
private def cmAN := PowerSeries.mk (fun n : ℕ => if n=0 then (1:ℕ) else 240 * ArithmeticFunction.sigma 3 n)
private def cmPN := Nat.Partition.genFun (fun _ _ => (1:ℕ))
private lemma cmAeval (z:ℍ) : HasSum (fun n => cmA.coeff n * (Q z)^n) (E₄ z) := by
  have h := ModularForm.hasSum_qExpansion E₄ (by norm_num : (0:ℝ)<1) one_mem_strictPeriods_SL z
  apply h.congr_fun
  intro n
  rw [cmA,PowerSeries.coeff_mk]
  change _ = (qExpansion 1 (E (k:=4) (by decide))).coeff n * _
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide),show bernoulli 4 = -1/30 by decide +kernel]
  split_ifs <;> norm_num
private lemma cmAp : PowerSeries.map (Nat.castRingHom ℂ) cmAN = cmA := by ext n; simp [cmA,cmAN]
private lemma cmPp : PowerSeries.map (Nat.castRingHom ℂ) cmPN = cmP := by ext n; simp [cmPN,cmP,Nat.Partition.coeff_genFun]
private lemma cmEeval (z:ℍ) : HasSum (fun n => cmE.coeff n*(Q z)^n) (eulerFunction (Q z)) := hasSum_eulerFunction_pentagonalSeries (Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos)
private lemma cmEpow (z:ℍ) : eulerFunction (Q z)^24 = discriminant z / Q z := by
  have hn := Function.Periodic.qParam_ne_zero (h:=1) (z:ℂ)
  have hq := Function.Periodic.norm_qParam_lt_one (by norm_num : (0:ℝ)<1) z.im_pos
  rw [discriminant_eq_q_prod, eulerFunction_eq_tprod hq]
  rw [← ((ModularForm.multipliable_one_sub_pow hq).hasProd.pow 24).tprod_eq]
  field_simp [hn]
private lemma cmPowEval {A : PowerSeries ℂ} {q a : ℂ} (h : HasSum (fun n => A.coeff n*q^n) a) (k:ℕ) : HasSum (fun n => (A^k).coeff n*q^n) (a^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
    intro n; by_cases h : n=0 <;> simp [h,PowerSeries.coeff_one]
  | succ k ih => rw [pow_succ,pow_succ];exact cuspCauchyProduct ih h
private lemma cmUniq (A : PowerSeries ℂ) (h : ∀ z:ℍ, HasSum (fun n => A.coeff n*(Q z)^n) ((0:ℂ))) : A=0 := by
  ext n
  have hu := ModularFormClass.qExpansion_coeff_unique (f:=(0:ModularForm 𝒮ℒ 0)) (c:=fun n => A.coeff n) (by norm_num : (0:ℝ)<1) one_mem_strictPeriods_SL h n
  simpa [UpperHalfPlane.qExpansion_zero] using hu
private lemma cmJEval : ∃ J : PowerSeries ℕ, J.coeff 0=1 ∧ ∀ z:ℍ, HasSum (fun n => (J.coeff n:ℂ)*(Q z)^n) (Q z*jp z) := by
  obtain ⟨j,g,w,h⟩ := cuspNormalizedBranchSeries
  let A := PowerSeries.mk (fun n => rc (j n))
  have he : A*cmE^24=cmA^3 := by
    apply sub_eq_zero.mp
    apply cmUniq
    intro z
    have hs := (cuspCauchyProduct (show HasSum (fun n => A.coeff n * (Q z)^n) (Q z*jp z) by simpa [A] using (h z).1) (cmPowEval (cmEeval z) 24)).sub (cmPowEval (cmAeval z) 3)
    rw [cmEpow,cuspJPQuotient] at hs
    convert hs using 1
    · funext n; rw [map_sub,sub_mul]
    · field_simp [discriminant_ne_zero z,Function.Periodic.qParam_ne_zero (h:=1) (z:ℂ)];ring
  let J := cmAN^3*cmPN^24
  have hj : PowerSeries.map (Nat.castRingHom ℂ) J = A := by
    dsimp [J]; rw [map_mul,map_pow,map_pow,cmAp,cmPp,←he]
    rw [mul_assoc,←mul_pow,mul_comm cmE cmP,cmPE,one_pow,mul_one]
  refine ⟨J,?_,fun z => ?_⟩
  · have hP0 : PowerSeries.constantCoeff cmPN = 1 := by rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [cmPN,Nat.Partition.coeff_genFun]
    simp [J,PowerSeries.coeff_zero_eq_constantCoeff_apply,cmAN,hP0]
  · have HH (n : ℕ) : (J.coeff n:ℂ) = rc (j n) := by have H := congrArg (PowerSeries.coeff n) hj; simpa [A] using H
    simpa only [HH] using (h z).1
private lemma cmShift {q v : ℂ} (hq:q≠0) (a:ℕ→ℕ) (h0:a 0=1) (hJ:HasSum (fun n => (a n:ℂ)*q^n) (q*v)) : HasSum (fun n => ((a (n+2):ℝ):ℂ)*q^(n+1)) (v-q⁻¹-(a 1:ℂ)) := by
  have H := ((hasSum_nat_add_iff' (f:=fun n => (a n:ℂ)*q^n) (g:=q*v) 2).mpr hJ).div_const q
  have hs : (∑ i ∈ Finset.range 2, (a i:ℂ)*q^i) = 1+(a 1:ℂ)*q := by simp [Finset.sum_range_succ,h0]
  rw [hs] at H
  have hv : (q*v-(1+(a 1:ℂ)*q))/q = v-q⁻¹-(a 1:ℂ) := by field_simp [hq];ring
  rw [hv] at H
  apply H.congr_fun
  intro n
  push_cast; rw [pow_succ q (n+1)]; field_simp [hq]
/-- The project j separates SL₂(Z)-orbits above height one. -/
theorem cmHighSeparation : CMHighSeparation := by
  obtain ⟨J,h0,hJ⟩ := cmJEval
  exact cmHighOfPositive (J.coeff 1:ℂ) (fun n => (J.coeff (n+2):ℝ)) (fun _ => Nat.cast_nonneg _) (fun z => cmShift (Function.Periodic.qParam_ne_zero _) (fun n => J.coeff n) h0 (hJ z))
end
end V7
