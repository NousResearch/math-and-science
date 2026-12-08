import Lemmas.TupleDimension
namespace E8So16InstantonComplex
private def rCodes : List ℕ := [64,967,3289,3934,5482,5869,6643,6772,259,323,1,65,131,195,2,66,133,197,4,68,137,201,8,72,145,209,16,80,161,225,32,96,190,254,63,127,130,194,3,67,132,196,5,69,136,200,9,73,144,208,17,81,160,224,33,97,191,255,62,126,260,324,6,70,264,328,10,74,272,336,18,82,288,352,34,98,319,383,61,125,520,584,12,76,528,592,20,84,544,608,36,100,575,639,59,123,1040,1104,24,88,1056,1120,40,104,1087,1151,55,119,2080,2144,48,112,2111,2175,47,111,4159,4223,31,95]
private def rr (i : Fin 120) := Fin.ofNat 128 (rCodes.getD i.val 0 / 128)
private def rc (i : Fin 120) := Fin.ofNat 128 (rCodes.getD i.val 0 % 128)
private theorem rok : ∀ i, rr i < rc i := by decide +kernel
private def rt (i : Fin 120) : IncTuple 2 := ⟨![rr i,rc i], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact rok i)⟩
private def z (i j : Fin 120) := so16Entry j (rr i) (rc i)
private def f8 (i : Fin 8) : Fin 120 := ⟨i.val,by omega⟩
private def pairing (i j : Fin 120) : ℤ := if i.val < 8 then ∑ k : Fin 8, z (f8 k) i * z (f8 k) j else z i i * z i j
private def den (i : Fin 120) : ℤ := if i.val < 8 then 8 else 1
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 20000 in
private theorem diag : ∀ i j, pairing i j = if i=j then den i else 0 := by decide +kernel
private noncomputable def ev (i : Fin 120) : Form 2 →ₗ[ℝ] ℝ := (LinearMap.proj (rt i)).comp (EuclideanSpace.equiv (IncTuple 2) ℝ).toLinearMap
private noncomputable def dual (i : Fin 120) : Form 2 →ₗ[ℝ] ℝ := if i.val < 8 then ∑ k : Fin 8, (z (f8 k) i : ℝ) • ev (f8 k) else (z i i : ℝ) • ev i
private theorem ev_apply (i j : Fin 120) : ev i (so16Form j) = (z i j : ℝ) := rfl
private theorem dual_apply (i j : Fin 120) : dual i (so16Form j) = if i=j then (den i : ℝ) else 0 := by
  calc
    _ = (pairing i j : ℝ) := by by_cases h : i.val < 8 <;> simp [dual,pairing,h,LinearMap.sum_apply,LinearMap.smul_apply,ev_apply,smul_eq_mul]
    _ = _ := by rw [diag]; simp
private theorem concrete_independent : LinearIndependent ℝ so16Form := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (dual i) hc
  simp only [map_sum,map_smul,dual_apply,map_zero,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  have hn : (den i : ℝ) ≠ 0 := by by_cases hi : i.val < 8 <;> norm_num [den,hi]
  exact (mul_eq_zero.mp h).resolve_right hn
theorem real_quadratic_dims : Module.finrank ℝ so16Subspace = 120 ∧ Module.finrank ℝ Q2 = 8008 := by
  have h : Module.finrank ℝ so16Subspace = 120 := (finrank_span_eq_card concrete_independent).trans (Fintype.card_fin 120)
  have t := so16Subspace.finrank_add_finrank_orthogonal
  change Module.finrank ℝ so16Subspace + Module.finrank ℝ Q2 = _ at t
  rw [h,form_dimension,Nat.choose_two_right] at t
  exact ⟨h,by omega⟩
end E8So16InstantonComplex
