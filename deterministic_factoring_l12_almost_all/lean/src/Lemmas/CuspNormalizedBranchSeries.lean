import Lemmas.CuspPoleDescent
import Lemmas.CuspNormalizedDeltaSeries
namespace V7
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
/-- Evaluation with absolute convergence of the formal Cauchy product. -/
theorem cuspCauchyProduct {A B : PowerSeries ℂ} {q a b : ℂ}
    (ha : HasSum (fun n => A.coeff n * q^n) a) (hb : HasSum (fun n => B.coeff n * q^n) b) : HasSum (fun n => (A*B).coeff n * q^n) (a*b) := by
  let f := fun n => A.coeff n * q^n
  let g := fun n => B.coeff n * q^n
  have hf : Summable (fun n => ‖f n‖) := (summable_norm_iff (f:=f)).2 ha.summable
  have hg : Summable (fun n => ‖g n‖) := (summable_norm_iff (f:=g)).2 hb.summable
  have h := summable_sum_mul_antidiagonal_of_summable_norm' (f:=f) (g:=g) hf ha.summable hg hb.summable
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' (f:=f) (g:=g) hf ha.summable hg hb.summable
  change HasSum f a at ha
  change HasSum g b at hb
  rw [ha.tsum_eq,hb.tsum_eq] at ht
  apply (h.hasSum_iff.mpr ht.symm).congr_fun
  intro n
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hi : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  dsimp only [f,g]; rw [←hi,pow_add]; ring
abbrev CuspEval (A : PowerSeries CuspCoeff) (F : ℍ → ℂ) := ∀ z, HasSum (fun n => (CuspSeries A).coeff n * (Q z)^n) (F z)
theorem CuspEval.mul {A B : PowerSeries CuspCoeff} {F G : ℍ → ℂ} (ha : CuspEval A F) (hb : CuspEval B G) : CuspEval (A*B) (fun z => F z * G z) := by
  intro z
  simp only [map_mul]; exact cuspCauchyProduct (ha z) (hb z)
theorem CuspEval.scale {A : PowerSeries CuspCoeff} {F : ℍ → ℂ} (ha : CuspEval A F) (s : CuspCoeff) : CuspEval (PowerSeries.C s * A) (fun z => (s : ℂ) * F z) := by
  intro z
  apply ((ha z).mul_left (s:ℂ)).congr_fun
  intro n
  rw [map_mul,PowerSeries.map_C,PowerSeries.coeff_C_mul,mul_assoc]; rfl
private lemma invConst : (1 / 1990656 : ℂ) ∈ CuspCoeff := by
  let a : R6 := IsLocalization.Away.invSelf (6:ℤ)
  have h := congrArg rc (IsLocalization.Away.mul_invSelf (S:=R6) (6:ℤ))
  change rc (algebraMap ℤ R6 6 * a) = rc 1 at h
  rw [map_mul,map_one] at h
  have ha : rc ((algebraMap ℤ R6) 6) = 6 := IsLocalization.Away.lift_eq (6:ℤ) (g:=Int.castRingHom ℂ) (by norm_num) 6
  rw [ha] at h
  have hh : rc a = 1/6 := by linear_combination h/6
  refine ⟨(6561: R6) * a^13, ?_⟩
  rw [map_mul,map_pow,hh,map_ofNat];norm_num
private lemma six_integral : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 E₆ := by
  refine ⟨PowerSeries.mk (fun n => if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℕ)), ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change _ = (PowerSeries.coeff n) (qExpansion 1 (E (k:=6) (by decide)))
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide), show bernoulli 6 = 1 / 42 by decide +kernel]
  split_ifs <;> norm_num
  exact Or.inl (map_ofNat rc.range.subtype 504)
theorem cuspRangeSeries (A : PowerSeries CuspCoeff) : ∃ c : ℕ → R6, ∀ n, rc (c n) = (CuspSeries A).coeff n := by
  have H (n : ℕ) : ∃ v : R6, rc v = (CuspSeries A).coeff n := by rw [PowerSeries.coeff_map];exact (A.coeff n).property
  exact Classical.axiomOfChoice H
/-- A common set of integral coefficients for all three normalized branch functions on the punctured unit disc. -/
theorem cuspNormalizedBranchSeries : ∃ (j g w : ℕ → R6), ∀ z : ℍ, let q := Q z; HasSum (fun n => rc (j n) * q^n) (q * jp z) ∧ HasSum (fun n => rc (g n) * q^n) (q * V7.g (aa z) (bb z)) ∧ HasSum (fun n => rc (w n) * q^n) (q * V7.w (aa z) (bb z)) := by
  obtain ⟨u,_,hu⟩ := cuspNormalizedDeltaSeries
  let U : PowerSeries CuspCoeff := ↑u⁻¹
  have hU : CuspEval U (fun z => Q z / discriminant z) := fun z => (hu z).2
  obtain ⟨A,hA⟩ := cuspFourIntegral
  obtain ⟨B,hB⟩ := six_integral
  have h4 : CuspEval A (⇑E₄) := by intro z; rw [hA]; exact ModularForm.hasSum_qExpansion E₄ (by norm_num) one_mem_strictPeriods_SL z
  have h6 : CuspEval B (⇑E₆) := by intro z; rw [hB]; exact ModularForm.hasSum_qExpansion E₆ (by norm_num) one_mem_strictPeriods_SL z
  let c : CuspCoeff := ⟨_,invConst⟩
  let d : CuspCoeff := ⟨1990656, ⟨1990656,map_ofNat rc 1990656⟩⟩
  have hJ := ((hU.mul h4).mul h4).mul h4
  have hG := (((hU.mul h4).mul h4).mul h6).scale c
  have hW := ((hU.mul h4).mul h6).scale d
  obtain ⟨j,hj⟩ := cuspRangeSeries (U*A*A*A)
  obtain ⟨g,hg⟩ := cuspRangeSeries (PowerSeries.C c * (U*A*A*B))
  obtain ⟨w,hw⟩ := cuspRangeSeries (PowerSeries.C d * (U*A*B))
  refine ⟨j,g,w,fun z => ?_⟩
  dsimp only
  constructor
  · simp only [hj,cuspJPQuotient]
    convert hJ z using 1 <;> ring
  constructor
  · simp only [hg]
    rw [V7.g,disc_eq_modularDiscriminant,aa_eq_neg_E₄_div,bb_eq_E₆_div]
    convert hG z using 1 <;> dsimp only [c] <;> ring
  · simp only [hw]
    rw [V7.w,disc_eq_modularDiscriminant,aa_eq_neg_E₄_div,bb_eq_E₆_div]
    convert hW z using 1 <;> dsimp only [d] <;> ring
end
end V7
