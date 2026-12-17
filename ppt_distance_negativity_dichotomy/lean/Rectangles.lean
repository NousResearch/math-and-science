import NousLib.BipartitePinchingRepair
/-!
# Exact Universal Sharp Constant c(m, n) = sup D_PT(ρ) / N(ρ) and Hostile Audit of Ganardi Conjecture 1

This module formally certifies:
1. **Audit & Convention Fidelity (Ganardi et al., Quantum 6, 654 (2022), arXiv:2111.11887v2):**
   - Exact invariance of `ppt`, `neg`, `dist`, and `opt` between `T_A` (`partialTranspose₁`) and
     `T_B` (`partialTranspose`), and under subsystem swap `I × J ≃ J × I`.
   - Exact equality `opt R = neg R` for all pure (rank-1) states in arbitrary finite dimensions
     (`pure_opt_eq_neg`, proving rank 2 is strictly minimal for any Conjecture 1 counterexample).
   - Formal proof that Claim #333's `2 × 3` counterexample family `rho z` (`z ≠ 0`) has exact
     matrix rank 2 (`rank_claim333_witness_eq_two`).
2. **Universal Refined Nonlinear Upper Bound & Strict Non-Attainment (All Finite `I × J`):**
   - Generalized additive-repair upper bound (`upper_of_additive_repair`).
   - `opt R ≤ d * neg R * (1 + neg R) / (1 + d * neg R) ≤ d * neg R` where `d = min |I| |J|`
     (`universalUpper_refined`, `universalUpper`), with strict non-attainment
     `opt R < d * neg R` on every NPT state whenever `d ≥ 2` (`universalUpper_strict`).
3. **Exact Universal Sharp Constant `c(m, n)` Across All Finite Dimensions:**
   - Descending-induction uniqueness of the `Φ_m`-weight for the explicit universal witness
     `H_wit m z = pt (A_wit m z) + B_wit m` on `Fin m × Fin (m + 1)` (`H_wit_not_mem_decomposableCone`),
     combined with Hahn–Banach primal-state extraction (`NousLib.BipartitePinchingRepair`) and
     elementary width bounds (`H_wit_width_bounds`).
   - **Main Theorem (`exact_sharp_constant_rect`):** For all `m, n ≥ 2` with `m ≠ n`,
     `sharpConstant m n = min m n`, strictly unattained on every state.
   - **Square-Dimension Theorem (`square_constant_bounds`):** For all `m ≥ 2`,
     `m - 1 ≤ sharpConstant m m ≤ m`.
-/

open Matrix ComplexOrder NousLib.BipartitePartialTranspose NousLib.BipartitePinchingRepair
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

noncomputable section

namespace GanardiSharp

variable {ι I J K L : Type}
  [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

abbrev M (i : Type) := Matrix i i ℂ
abbrev pt := @partialTranspose I J
abbrev tn := @traceNorm

def state (R : M ι) : Prop := R.PosSemidef ∧ R.trace = 1
def ppt (S : M (I × J)) : Prop := state S ∧ (pt S).PosSemidef
def neg (R : M (I × J)) : ℝ := (tn (pt R) - 1) / 2
def dist (R S : M (I × J)) : ℝ := tn (pt R - pt S) / 2
def opt (R : M (I × J)) : ℝ := sInf {d | ∃ S, ppt S ∧ d = dist R S}

/-- The universal sharp constant `c(m, n) = sup {opt R / neg R | state R ∧ 0 < neg R}`. -/
def sharpConstant (m n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ R : M (Fin m × Fin n), state R ∧ 0 < neg R ∧ r = opt R / neg R}

/-! ### Basic Properties, Lower Bound, and Audit Invariance Theorems -/

lemma neg_nonneg {R : M (I × J)} (hr : state R) : 0 ≤ neg R := by
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by rw [partialTranspose_trace]; exact hr.2
  have hle := traceNorm_dual_le hx
    (by rw [show (1 : M (I × J)) + 1 = (2 : ℝ) • 1 by rw [two_smul]]
        exact Matrix.PosSemidef.one.smul (by norm_num))
    (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  rw [one_mul, tx, Complex.one_re] at hle
  unfold neg; linarith

lemma ppt_nonempty_of_state {R : M (I × J)} (hr : state R) : ∃ S : M (I × J), ppt S := by
  have hne : Nonempty (I × J) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : R.trace = 0 := by simp [Matrix.trace]
    rw [hr.2] at htr; exact one_ne_zero htr
  let p := hne.some
  let S : M (I × J) := vecMulVec (Pi.single p 1) (star (Pi.single p 1))
  have hS_psd : S.PosSemidef := posSemidef_vecMulVec_self_star _
  have hS_tr : S.trace = 1 := by simp [S, Matrix.trace, vecMulVec_apply, Pi.single_apply]
  have hS_pt : pt S = S := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [pt, partialTranspose, S, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases h1 : (a, d) = p <;> by_cases h2 : (c, b) = p <;>
      by_cases h3 : (a, b) = p <;> by_cases h4 : (c, d) = p <;>
      rcases p with ⟨p1, p2⟩ <;> simp_all [Prod.ext_iff]
  exact ⟨S, ⟨hS_psd, hS_tr⟩, by rw [hS_pt]; exact hS_psd⟩

lemma dist_bddBelow (R : M (I × J)) :
    BddBelow {d | ∃ S, ppt S ∧ d = dist R S} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨S, _, rfl⟩
  exact div_nonneg (traceNorm_nonneg _) (by norm_num)

/-- Ganardi et al. Eq. (9): `N(ρ) ≤ D_PT(ρ)` for every bipartite density matrix. -/
theorem opt_ge_neg {R : M (I × J)} (hr : state R) : neg R ≤ opt R := by
  obtain ⟨S₀, hS₀⟩ := ppt_nonempty_of_state hr
  refine le_csInf ⟨dist R S₀, S₀, hS₀, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  let f : ℝ → ℝ := fun t => if t < 0 then -1 else 1
  let F := cfc f X
  have hc := (Matrix.finite_real_spectrum (A := X)).continuousOn f
  have hp' : (1 + F).PosSemidef := by
    apply nonneg_iff_posSemidef.mp; unfold F
    rw [← cfc_one ℝ X hx.isSelfAdjoint, ← cfc_add X 1 f (hg := hc)]
    apply cfc_nonneg; intro t _; simp [f]; split <;> norm_num
  have hm' : (1 - F).PosSemidef := by
    apply nonneg_iff_posSemidef.mp; unfold F
    rw [← cfc_one ℝ X hx.isSelfAdjoint, ← cfc_sub 1 f X (hg := hc)]
    apply cfc_nonneg; intro t _; simp [f]; split <;> norm_num
  have hFX : (F * X).trace.re = tn X := by
    have h : (fun t => f t * id t) = (fun t : ℝ => |t|) := by
      funext t; simp only [f, id]
      split <;> simp_all only [neg_one_mul, one_mul, abs_of_neg, abs_of_nonneg, not_lt]
    have k := cfc_mul f id X hc (by fun_prop)
    rw [h, cfc_id ℝ X hx.isSelfAdjoint, cfc_abs_eq_sqrt_conjTranspose_mul hx] at k
    unfold tn traceNorm F; rw [k]
  have hFS : (F * pt S).trace.re ≤ 1 := by
    have h1 := trace_mul_posSemidef_re_nonneg hm' hS.2
    have htr : (pt S).trace = 1 := by rw [partialTranspose_trace]; exact hS.1.2
    simp only [sub_mul, one_mul, trace_sub, htr, Complex.sub_re, Complex.one_re] at h1
    linarith
  have hd := traceNorm_dual_le (hx.sub hS.2.isHermitian) hp' hm'
  rw [mul_sub, trace_sub, Complex.sub_re, hFX] at hd
  unfold neg dist
  linarith

/-- Decomposable dual lower bound `-(H * pt R).trace.re ≤ w * dist R S`. -/
lemma lower {R S A B H : M (I × J)} (hr : state R) (hs : ppt S) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (h : H = pt A + B) {l w : ℝ} (hw : 0 < w)
    (hp : (l • (1 : M (I × J)) + H).PosSemidef)
    (hm : ((w - l) • (1 : M (I × J)) - H).PosSemidef) :
    -(H * pt R).trace.re ≤ w * dist R S := by
  let G := l • (1 : M (I × J)) + H
  let F := 1 - (2 / w) • G
  have p : (1 + F).PosSemidef := by
    have e : 1 + F = (2 / w) • ((w - l) • (1 : M (I × J)) - H) := by
      have e' : (2 / w) * w = 2 := div_mul_cancel₀ _ hw.ne'
      unfold F G; rw [sub_smul, smul_sub, smul_sub, smul_smul, e', two_smul, smul_add]; abel
    rw [e]; exact hm.smul (by positivity : (0 : ℝ) ≤ 2 / w)
  have m : (1 - F).PosSemidef := by
    unfold F; rw [sub_sub_cancel]; exact hp.smul (by positivity : (0 : ℝ) ≤ 2 / w)
  have b := traceNorm_dual_le ((partialTranspose_isHermitian hr.1.isHermitian).sub hs.2.isHermitian) p m
  have t : 0 ≤ (H * pt S).trace.re := by
    rw [h, add_mul, trace_add, partialTranspose_trace_mul, Complex.add_re]
    exact add_nonneg (trace_mul_posSemidef_re_nonneg ha hs.1.1)
      (trace_mul_posSemidef_re_nonneg hb hs.2)
  unfold F G at b
  simp only [sub_mul, one_mul, Matrix.smul_mul, add_mul, mul_sub, trace_smul, trace_add, trace_sub,
    partialTranspose_trace, hr.2, hs.1.2, Complex.add_re, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at b
  unfold dist tn
  field_simp at b
  linarith

lemma lower_opt {R A B H : M (I × J)} (hr : state R) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (h : H = pt A + B) {l w : ℝ} (hw : 0 < w)
    (hp : (l • (1 : M (I × J)) + H).PosSemidef)
    (hm : ((w - l) • (1 : M (I × J)) - H).PosSemidef) :
    -(H * pt R).trace.re ≤ w * opt R := by
  obtain ⟨S₀, hS₀⟩ := ppt_nonempty_of_state hr
  have hinf : -(H * pt R).trace.re / w ≤ opt R := by
    refine le_csInf ⟨dist R S₀, S₀, hS₀, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    rw [div_le_iff₀ hw, mul_comm]
    exact lower hr hS ha hb h hw hp hm
  rwa [div_le_iff₀ hw, mul_comm] at hinf

/-- Trace norm is invariant under full matrix transposition for Hermitian matrices. -/
lemma traceNorm_transpose {X : M ι} (hx : X.IsHermitian) : tn Xᵀ = tn X := by
  have hxT : Xᵀ.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hx.apply j i
  let B := CFC.sqrt (Xᴴ * X)
  have hB_psd : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_sq : B * B = X * X := by
    calc B * B = Xᴴ * X := CFC.sqrt_mul_sqrt_self (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).nonneg
      _ = X * X := by rw [hx.eq]
  have hBT_sq : Bᵀ * Bᵀ = Xᵀ * Xᵀ := by
    rw [← transpose_mul, hB_sq, transpose_mul]
  have hBT_abs : CFC.sqrt ((Xᵀ)ᴴ * Xᵀ) = Bᵀ := by
    rw [← cfc_abs_eq_sqrt_conjTranspose_mul hxT]
    exact cfc_abs_eq_of_posSemidef_sq hxT hB_psd.transpose hBT_sq
  unfold tn traceNorm
  rw [hBT_abs, trace_transpose]

/-- Audit Invariance 1 (`T_A ↔ T_B`): PPT, negativity, and partial-transpose distance are
invariant under choosing first-subsystem (`partialTranspose₁`) vs. second-subsystem
(`partialTranspose`) transposition. -/
theorem ppt_partialTranspose₁_iff (S : M (I × J)) :
    (partialTranspose₁ S).PosSemidef ↔ (partialTranspose S).PosSemidef := by
  rw [partialTranspose₁_eq_transpose_partialTranspose]
  exact ⟨fun h => by simpa using h.transpose, fun h => h.transpose⟩

theorem neg_partialTranspose₁_eq {R : M (I × J)} (hr : R.IsHermitian) :
    (tn (partialTranspose₁ R) - 1) / 2 = neg R := by
  rw [partialTranspose₁_eq_transpose_partialTranspose,
    traceNorm_transpose (partialTranspose_isHermitian hr)]
  rfl

theorem dist_partialTranspose₁_eq {R S : M (I × J)} (hr : R.IsHermitian) (hs : S.IsHermitian) :
    tn (partialTranspose₁ R - partialTranspose₁ S) / 2 = dist R S := by
  rw [partialTranspose₁_eq_transpose_partialTranspose,
    partialTranspose₁_eq_transpose_partialTranspose, ← transpose_sub,
    traceNorm_transpose ((partialTranspose_isHermitian hr).sub (partialTranspose_isHermitian hs))]
  rfl

/-- Audit Invariance 2 (Subsystem Swap `I × J ≃ J × I`): swapping Alice and Bob preserves
`state`, `ppt`, `neg`, `dist`, and `opt`. -/
def swapMat (A : M (I × J)) : M (J × I) :=
  Matrix.of fun i j => A (i.2, i.1) (j.2, j.1)

lemma swapMat_swapMat (A : M (I × J)) : swapMat (swapMat A) = A := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma swapMat_mul (A B : M (I × J)) : swapMat (A * B) = swapMat A * swapMat B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [swapMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma swapMat_conjTranspose (A : M (I × J)) : (swapMat A)ᴴ = swapMat Aᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma swapMat_trace (A : M (I × J)) : (swapMat A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, swapMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma swapMat_posSemidef_iff (A : M (I × J)) : (swapMat A).PosSemidef ↔ A.PosSemidef := by
  let e : (J × I) ≃ (I × J) := Equiv.prodComm J I
  change (A.submatrix e e).PosSemidef ↔ A.PosSemidef
  constructor
  · intro h
    have h' := h.submatrix e.symm
    convert h' using 1
    ext ⟨i, j⟩ ⟨k, l⟩; rfl
  · exact fun h => h.submatrix e

lemma swapMat_partialTranspose (A : M (I × J)) :
    partialTranspose (swapMat A) = swapMat (partialTranspose₁ A) := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma traceNorm_swapMat {A : M (I × J)} (hA : A.IsHermitian) :
    tn (swapMat A) = tn A := by
  have hAs : (swapMat A).IsHermitian := by
    rw [Matrix.IsHermitian, swapMat_conjTranspose, hA.eq]
  let B := CFC.sqrt (Aᴴ * A)
  have hB_psd : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_sq : B * B = A * A := by
    calc B * B = Aᴴ * A := CFC.sqrt_mul_sqrt_self (Aᴴ * A) (posSemidef_conjTranspose_mul_self A).nonneg
      _ = A * A := by rw [hA.eq]
  have hBs_sq : swapMat B * swapMat B = swapMat A * swapMat A := by
    rw [← swapMat_mul, hB_sq, swapMat_mul]
  have hBs_abs : CFC.sqrt ((swapMat A)ᴴ * swapMat A) = swapMat B := by
    rw [← cfc_abs_eq_sqrt_conjTranspose_mul hAs]
    exact cfc_abs_eq_of_posSemidef_sq hAs ((swapMat_posSemidef_iff B).mpr hB_psd) hBs_sq
  unfold tn traceNorm
  rw [hBs_abs, swapMat_trace]

lemma swap_state_iff (R : M (I × J)) : state (swapMat R) ↔ state R := by
  simp only [state, swapMat_posSemidef_iff, swapMat_trace]

lemma swap_ppt_iff (S : M (I × J)) : ppt (swapMat S) ↔ ppt S := by
  simp only [ppt, swap_state_iff, pt, swapMat_partialTranspose, swapMat_posSemidef_iff,
    ppt_partialTranspose₁_iff]

lemma neg_swap {R : M (I × J)} (hR : R.IsHermitian) : neg (swapMat R) = neg R := by
  unfold neg pt
  rw [swapMat_partialTranspose, traceNorm_swapMat (partialTranspose₁_isHermitian hR),
    partialTranspose₁_eq_transpose_partialTranspose,
    traceNorm_transpose (partialTranspose_isHermitian hR)]

lemma dist_swap {R S : M (I × J)} (hR : R.IsHermitian) (hS : S.IsHermitian) :
    dist (swapMat R) (swapMat S) = dist R S := by
  unfold dist pt
  have hsub : partialTranspose (swapMat R) - partialTranspose (swapMat S) =
      swapMat (partialTranspose₁ R - partialTranspose₁ S) := by
    ext ⟨i, j⟩ ⟨k, l⟩; rfl
  rw [hsub, traceNorm_swapMat ((partialTranspose₁_isHermitian hR).sub (partialTranspose₁_isHermitian hS)),
    partialTranspose₁_eq_transpose_partialTranspose,
    partialTranspose₁_eq_transpose_partialTranspose, ← transpose_sub,
    traceNorm_transpose ((partialTranspose_isHermitian hR).sub (partialTranspose_isHermitian hS))]

theorem opt_swap {R : M (I × J)} (hR : R.IsHermitian) : opt (swapMat R) = opt R := by
  unfold opt
  congr 1
  ext d
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨swapMat S, ?_, ?_⟩
    · have hS' : ppt (swapMat (swapMat S)) := by rwa [swapMat_swapMat]
      exact (swap_ppt_iff (swapMat S)).mp hS'
    · have := dist_swap hR ((swap_ppt_iff (swapMat S)).mp (by rwa [swapMat_swapMat])).1.1.isHermitian
      rw [swapMat_swapMat] at this; exact this
  · rintro ⟨S, hS, rfl⟩
    exact ⟨swapMat S, (swap_ppt_iff S).mpr hS, (dist_swap hR hS.1.1.isHermitian).symm⟩

/-- Audit Minimality Theorem 1 (Rank-1 Pure States): every pure bipartite state in any finite
dimension satisfies Ganardi Conjecture 1 with exact equality `opt R = neg R`. Hence rank 2 is
strictly minimal for any counterexample. -/
theorem pure_opt_eq_neg {x : I × J → ℂ} (hR : state (vecMulVec x (star x))) :
    opt (vecMulVec x (star x)) = neg (vecMulVec x (star x)) := by
  let R := vecMulVec x (star x)
  apply le_antisymm _ (opt_ge_neg hR)
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hR.1.isHermitian
  have tx : X.trace = 1 := by rw [partialTranspose_trace]; exact hR.2
  let D := cfc (fun t : ℝ => |t|) X
  have hD_tr : D.trace.re = tn X := by
    unfold tn traceNorm D; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]
  have hD_pt : (pt D).PosSemidef := pure_binegativity_posSemidef x
  have ha : X ≤ D := by
    have h := (cfc_le_iff (id : ℝ → ℝ) (fun t => |t|) X (ha := hx.isSelfAdjoint)).2
      (fun t _ => le_abs_self t)
    rwa [cfc_id ℝ X hx.isSelfAdjoint] at h
  have hb : -X ≤ D := by
    have h := (cfc_le_iff (fun t : ℝ => -id t) (fun t => |t|) X (ha := hx.isSelfAdjoint)).2
      (fun t _ => neg_le_abs t)
    rwa [cfc_neg, cfc_id ℝ X hx.isSelfAdjoint] at h
  let Xp := (1 / 2 : ℝ) • (D + X)
  let Y := (1 / 2 : ℝ) • (D - X)
  have hXp_psd : Xp.PosSemidef := by
    have e : D + X = D - -X := by abel
    rw [show Xp = (1 / 2 : ℝ) • (D - -X) by unfold Xp; rw [e]]
    exact (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)).smul (by norm_num)
  have hY_psd : Y.PosSemidef :=
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)).smul (by norm_num)
  have hXp_pt : (pt Xp).PosSemidef := by
    have e : pt Xp = (1 / 2 : ℝ) • (pt D + R) := by
      ext i j; simp [Xp, X, pt, partialTranspose, Complex.real_smul]
    rw [e]; exact (hD_pt.add hR.1).smul (by norm_num)
  have hN0 : 0 ≤ neg R := neg_nonneg hR
  have hden : 0 < 1 + neg R := by linarith
  have hXp_tr_re : Xp.trace.re = 1 + neg R := by
    unfold Xp neg; rw [trace_smul, trace_add, tx]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, hD_tr, Complex.one_re]
    ring
  have hXp_tr : Xp.trace = ((1 + neg R : ℝ) : ℂ) :=
    Complex.ext hXp_tr_re (Complex.nonneg_iff.mp hXp_psd.trace_nonneg).2.symm
  let W := (1 + neg R)⁻¹ • Xp
  have hW_psd : W.PosSemidef := hXp_psd.smul (inv_nonneg.mpr hden.le)
  have hW_tr : W.trace = 1 := by
    rw [show W = (1 + neg R)⁻¹ • Xp from rfl, trace_smul, hXp_tr, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hden.ne')]
  have hS_ppt : ppt (pt W) := by
    refine ⟨⟨?_, ?_⟩, by unfold pt; rw [partialTranspose_involutive]; exact hW_psd⟩
    · have e : pt W = (1 + neg R)⁻¹ • pt Xp := by ext i j; rfl
      rw [e]; exact hXp_pt.smul (inv_nonneg.mpr hden.le)
    · rw [partialTranspose_trace]; exact hW_tr
  have hdiff : X - W + Y = (neg R / (1 + neg R)) • Xp := by
    have hW1 : (1 + neg R) • W = Xp := smul_inv_smul₀ hden.ne' Xp
    have hXY : X + Y = Xp := by unfold Xp Y; module
    apply smul_right_injective (M (I × J)) hden.ne'
    dsimp only
    rw [smul_add, smul_sub, hW1]
    have hsc : (1 + neg R) • ((neg R / (1 + neg R)) • Xp) = neg R • Xp := by
      rw [smul_smul, mul_div_cancel₀ _ hden.ne']
    rw [hsc, add_smul, one_smul, add_smul, one_smul]
    calc X + neg R • X - Xp + (Y + neg R • Y)
        = (X + Y) + neg R • (X + Y) - Xp := by rw [smul_add]; abel
      _ = neg R • Xp := by rw [hXY]; abel
  have hu := traceNorm_le_of_posSemidef_repair (hx.sub hW_psd.isHermitian) hY_psd
    (by rw [hdiff]; exact hXp_psd.smul (div_nonneg hN0 hden.le))
  rw [trace_sub, tx, hW_tr, sub_self, Complex.zero_re] at hu
  have hY_tr : Y.trace.re = neg R := by
    unfold Y neg; rw [trace_smul, trace_sub, tx]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, hD_tr, Complex.one_re]
    ring
  have hdist : dist R (pt W) ≤ neg R := by
    unfold dist pt
    rw [partialTranspose_involutive]
    change tn (X - W) / 2 ≤ neg R
    rw [hY_tr] at hu; linarith
  exact le_trans (csInf_le (dist_bddBelow R) ⟨pt W, hS_ppt, rfl⟩) hdist

/-- Audit Minimality Theorem 2 (Exact Rank 2 of Claim #333 Witness):
for every `z ≠ 0`, the `2 × 3` state `rho z` from Claim #333 has exact matrix rank `2`. -/
theorem rank_claim333_witness_eq_two (z : ℝ) (hz : z ≠ 0) :
    let v : Fin 2 × Fin 3 → ℂ := fun i => ![![(z^2 : ℂ), 0, (z : ℂ)], ![0, (z^2 : ℂ), 0]] i.1 i.2
    let e : Fin 2 × Fin 3 → ℂ := Pi.single (1, 2) 1
    let R : M (Fin 2 × Fin 3) := vecMulVec v (star v) + vecMulVec e (star e)
    let rho : M (Fin 2 × Fin 3) := (1 + z^2 + 2*z^4)⁻¹ • R
    rho.rank = 2 := by
  intro v e R rho
  have hTpos : (0 : ℝ) < 1 + z ^ 2 + 2 * z ^ 4 := by positivity
  have hTne : (((1 + z ^ 2 + 2 * z ^ 4)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero hTpos.ne')
  have hrank_smul : rho.rank = R.rank := by
    unfold Matrix.rank
    let c : ℂ := ((1 + z ^ 2 + 2 * z ^ 4)⁻¹ : ℝ)
    have hlin : rho.mulVecLin = c • R.mulVecLin := by
      ext x i; simp [rho, c, Complex.real_smul]
    have hrange : LinearMap.range (c • R.mulVecLin) = LinearMap.range R.mulVecLin := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨c • x, by simp⟩
      · rintro ⟨x, rfl⟩
        have hcne : c ≠ 0 := hTne
        exact ⟨c⁻¹ • x, by simp [smul_smul, inv_mul_cancel₀ hcne]⟩
    rw [hlin, hrange]
  rw [hrank_smul]
  have hR_mul (x : Fin 2 × Fin 3 → ℂ) : R *ᵥ x = (star v ⬝ᵥ x) • v + (star e ⬝ᵥ x) • e := by
    ext i
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.add_apply, vecMulVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
  have hR_le : R.rank ≤ 2 := by
    unfold Matrix.rank
    have hsub : LinearMap.range R.mulVecLin ≤ Submodule.span ℂ ({v, e} : Set (Fin 2 × Fin 3 → ℂ)) := by
      rintro y ⟨x, rfl⟩
      change R *ᵥ x ∈ _
      rw [hR_mul x]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    calc Module.finrank ℂ (LinearMap.range R.mulVecLin)
        ≤ Module.finrank ℂ (Submodule.span ℂ ({v, e} : Set (Fin 2 × Fin 3 → ℂ))) :=
          Submodule.finrank_mono hsub
      _ ≤ ({v, e} : Finset (Fin 2 × Fin 3 → ℂ)).card := by
          simpa [Finset.coe_insert, Finset.coe_singleton] using
            finrank_span_le_card ({v, e} : Set (Fin 2 × Fin 3 → ℂ))
      _ ≤ 2 := Finset.card_le_two
  have hR_ge : 2 ≤ R.rank := by
    unfold Matrix.rank
    let f : Fin 2 → (Fin 2 × Fin 3 → ℂ) := ![v, e]
    have hli : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h02 := congrFun hg (0, 2)
      have h12 := congrFun hg (1, 2)
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        f, Matrix.cons_val_zero, Matrix.cons_val_one, v, e, Pi.single_apply] at h02 h12
      norm_num at h02 h12
      have hg0 : g 0 = 0 := h02.resolve_right hz
      fin_cases i
      · exact hg0
      · exact h12
    have hspan : Submodule.span ℂ (Set.range f) ≤ LinearMap.range R.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · have hv_orth : star e ⬝ᵥ v = 0 := by
          simp [dotProduct, e, v, Pi.single_apply]
        have hv_norm : star v ⬝ᵥ v = ((z ^ 2 + 2 * z ^ 4 : ℝ) : ℂ) := by
          simp only [dotProduct, v, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
            Fin.sum_univ_three]
          norm_num; ring
        have hvn_pos : (0 : ℝ) < z ^ 2 + 2 * z ^ 4 := by positivity
        have hvn_ne : ((z ^ 2 + 2 * z ^ 4 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hvn_pos.ne'
        refine ⟨(((z ^ 2 + 2 * z ^ 4 : ℝ) : ℂ)⁻¹) • v, ?_⟩
        change R *ᵥ ((((z ^ 2 + 2 * z ^ 4 : ℝ) : ℂ)⁻¹) • v) = v
        rw [Matrix.mulVec_smul, hR_mul v, hv_orth, zero_smul, add_zero, hv_norm, smul_smul,
          inv_mul_cancel₀ hvn_ne, one_smul]
      · have he_orth : star v ⬝ᵥ e = 0 := by
          simp [dotProduct, e, v, Pi.single_apply]
        have he_norm : star e ⬝ᵥ e = 1 := by
          simp [dotProduct, e, Pi.single_apply]
        refine ⟨e, ?_⟩
        change R *ᵥ e = e
        rw [hR_mul e, he_orth, zero_smul, zero_add, he_norm, one_smul]
    calc 2 = Fintype.card (Fin 2) := by simp
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℂ (LinearMap.range R.mulVecLin) := Submodule.finrank_mono hspan
  omega

/-! ### Suite 2: Universal Refined Nonlinear Upper Bound & Strict Non-Attainment -/

/-- Generalized additive-repair upper bound: any `Q ≥ 0` satisfying `pt R + Q ≥ 0` AND
`R + pt Q ≥ 0` (strictly weaker than `Q ≥ Y` and `Q` PPT!) yields
`opt R ≤ q * (1 + neg R) / (1 + q)` where `q = Re Tr(Q)`. -/
theorem upper_of_additive_repair {R Q : M (I × J)} (hr : state R)
    (hq : Q.PosSemidef) (h1 : (pt R + Q).PosSemidef) (h2 : (R + pt Q).PosSemidef) :
    let q := Q.trace.re
    opt R ≤ q * (1 + neg R) / (1 + q) := by
  dsimp only
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by rw [partialTranspose_trace]; exact hr.2
  let D := cfc (fun x : ℝ => |x|) X
  have ha : X ≤ D := by
    have h := (cfc_le_iff (id : ℝ → ℝ) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2
      (fun x _ => le_abs_self x)
    rwa [cfc_id ℝ X hx.isSelfAdjoint] at h
  have hb : -X ≤ D := by
    have h := (cfc_le_iff (fun x : ℝ => -id x) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2
      (fun x _ => neg_le_abs x)
    rwa [cfc_neg, cfc_id ℝ X hx.isSelfAdjoint] at h
  let Y := (1 / 2 : ℝ) • (D - X)
  have hy : Y.PosSemidef := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)).smul (by norm_num)
  have hxy : (X + Y).PosSemidef := by
    have e : X + Y = (1 / 2 : ℝ) • (D - -X) := by unfold Y; module
    rw [e]; exact (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)).smul (by norm_num)
  have hny : Y.trace.re = neg R := by
    have e : tn (pt R) = D.trace.re := by
      unfold tn traceNorm D; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]
    unfold neg; rw [e]; unfold Y
    rw [trace_smul, trace_sub, tx]; simp [Complex.real_smul]; ring
  let q := Q.trace.re
  have hq0 : 0 ≤ q := (Complex.nonneg_iff.mp hq.trace_nonneg).1
  have hden : 0 < 1 + q := by positivity
  have qt : Q.trace = (q : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hq.trace_nonneg).2.symm
  let W := (1 + q)⁻¹ • (X + Q)
  have hw : W.PosSemidef := h1.smul (inv_nonneg.mpr hden.le)
  have tw : W.trace = 1 := by
    rw [show W = (1 + q)⁻¹ • (X + Q) from rfl, trace_smul, trace_add, tx, qt, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
      inv_mul_cancel₀ (by exact_mod_cast hden.ne')]
  have hp : ppt (pt W) := by
    refine ⟨⟨?_, ?_⟩, by unfold pt; rw [partialTranspose_involutive]; exact hw⟩
    · have e : pt W = (1 + q)⁻¹ • (R + pt Q) := by
        ext i j; simp [W, X, pt, partialTranspose, Complex.real_smul]
      rw [e]; exact h2.smul (inv_nonneg.mpr hden.le)
    · rw [partialTranspose_trace]; exact tw
  let Z := (1 + q)⁻¹ • (Q + q • Y)
  have hz : Z.PosSemidef := (hq.add (hy.smul hq0)).smul (inv_nonneg.mpr hden.le)
  have hpos : (X - W + Z).PosSemidef := by
    have heq : X - W + Z = (q / (1 + q)) • (X + Y) := by
      have hW : (1 + q) • W = X + Q := smul_inv_smul₀ hden.ne' _
      have hZ : (1 + q) • Z = Q + q • Y := smul_inv_smul₀ hden.ne' _
      apply smul_right_injective (M (I × J)) hden.ne'
      dsimp only
      rw [smul_add, smul_sub, hW, hZ]
      have hsc : (1 + q) • ((q / (1 + q)) • (X + Y)) = q • (X + Y) := by
        rw [smul_smul, mul_div_cancel₀ _ hden.ne']
      rw [hsc, add_smul, one_smul, smul_add]; abel
    rw [heq]; exact hxy.smul (div_nonneg hq0 hden.le)
  have hu := traceNorm_le_of_posSemidef_repair (hx.sub hw.isHermitian) hz hpos
  rw [trace_sub, tx, tw, sub_self, Complex.zero_re] at hu
  have hzt : Z.trace.re = q * (1 + neg R) / (1 + q) := by
    unfold Z
    rw [trace_smul, trace_add, trace_smul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, hny]
    change (1 + q)⁻¹ * (q + q * neg R) = q * (1 + neg R) / (1 + q)
    ring
  have he : dist R (pt W) ≤ q * (1 + neg R) / (1 + q) := by
    unfold dist pt
    rw [partialTranspose_involutive]
    change tn (X - W) / 2 ≤ q * (1 + neg R) / (1 + q)
    rw [hzt] at hu; linarith
  exact le_trans (csInf_le (dist_bddBelow R) ⟨pt W, hp, rfl⟩) he

/-- Universal refined nonlinear upper bound across all finite bipartite dimensions `I × J`:
`opt R ≤ d * neg R * (1 + neg R) / (1 + d * neg R)` where `d = min |I| |J|`. -/
theorem universalUpper_refined {R : M (I × J)} (hr : state R) :
    let d : ℝ := min (Fintype.card I : ℝ) (Fintype.card J : ℝ)
    opt R ≤ d * neg R * (1 + neg R) / (1 + d * neg R) := by
  dsimp only
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by rw [partialTranspose_trace]; exact hr.2
  let D := cfc (fun x : ℝ => |x|) X
  have ha : X ≤ D := by
    have h := (cfc_le_iff (id : ℝ → ℝ) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2
      (fun x _ => le_abs_self x)
    rwa [cfc_id ℝ X hx.isSelfAdjoint] at h
  have hb : -X ≤ D := by
    have h := (cfc_le_iff (fun x : ℝ => -id x) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2
      (fun x _ => neg_le_abs x)
    rwa [cfc_neg, cfc_id ℝ X hx.isSelfAdjoint] at h
  let Y := (1 / 2 : ℝ) • (D - X)
  have hy : Y.PosSemidef := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)).smul (by norm_num)
  have hxy : (X + Y).PosSemidef := by
    have e : X + Y = (1 / 2 : ℝ) • (D - -X) := by unfold Y; module
    rw [e]; exact (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)).smul (by norm_num)
  have hny : Y.trace.re = neg R := by
    have e : tn (pt R) = D.trace.re := by
      unfold tn traceNorm D; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]
    unfold neg; rw [e]; unfold Y
    rw [trace_smul, trace_sub, tx]; simp [Complex.real_smul]; ring
  obtain ⟨Q, hq, hpt, hd, ht⟩ := ppt_domination_min_dim hy
  have h1 : (pt R + Q).PosSemidef := by
    have p := hxy.add hd
    rwa [show X + Y + (Q - Y) = pt R + Q by unfold X; abel] at p
  have h2 : (R + pt Q).PosSemidef := hr.1.add hpt
  have hub := upper_of_additive_repair hr hq h1 h2
  have hq_eq : Q.trace.re = min (Fintype.card I : ℝ) (Fintype.card J : ℝ) * neg R := by
    rw [ht, Complex.mul_re]
    have hmin : ((min (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) =
        min (Fintype.card I : ℝ) (Fintype.card J : ℝ) := by
      push_cast; rfl
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hny, hmin]
  simpa only [hq_eq] using hub

/-- Universal linear upper bound: `opt R ≤ min |I| |J| * neg R` for every finite bipartite state. -/
theorem universalUpper {R : M (I × J)} (hr : state R) :
    opt R ≤ min (Fintype.card I : ℝ) (Fintype.card J : ℝ) * neg R := by
  let d : ℝ := min (Fintype.card I : ℝ) (Fintype.card J : ℝ)
  have h1 := universalUpper_refined hr
  have hn : 0 ≤ neg R := neg_nonneg hr
  have hd : 1 ≤ d := by
    have hne : Nonempty (I × J) := by
      by_contra h; rw [not_nonempty_iff] at h
      have htr : R.trace = 0 := by simp [Matrix.trace]
      rw [hr.2] at htr; exact one_ne_zero htr
    exact le_min (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨hne.some.1⟩)
      (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨hne.some.2⟩)
  have hden : 0 < 1 + d * neg R := by positivity
  refine le_trans h1 ?_
  change d * neg R * (1 + neg R) / (1 + d * neg R) ≤ d * neg R
  rw [div_le_iff₀ hden]
  have hnn : 0 ≤ d * neg R * neg R * (d - 1) := by
    have hd1 : 0 ≤ d - 1 := by linarith
    have hd0 : 0 ≤ d := by linarith
    positivity
  linarith

/-- Strict non-attainment of `min |I| |J|` on every NPT state whenever `min |I| |J| ≥ 2`. -/
theorem universalUpper_strict {R : M (I × J)} (hr : state R)
    (hi : 2 ≤ Fintype.card I) (hj : 2 ≤ Fintype.card J) (hpos : 0 < neg R) :
    opt R < min (Fintype.card I : ℝ) (Fintype.card J : ℝ) * neg R := by
  let d : ℝ := min (Fintype.card I : ℝ) (Fintype.card J : ℝ)
  have hd : 2 ≤ d := le_min (by exact_mod_cast hi) (by exact_mod_cast hj)
  have hden : 0 < 1 + d * neg R := by positivity
  refine lt_of_le_of_lt (universalUpper_refined hr) ?_
  change d * neg R * (1 + neg R) / (1 + d * neg R) < d * neg R
  rw [div_lt_iff₀ hden]
  have hpos' : 0 < d * neg R * neg R * (d - 1) := by
    have hd1 : 0 < d - 1 := by linarith
    have hd0 : 0 < d := by linarith
    positivity
  linarith

/-! ### Suite 3: Universal Sharp Witness on `Fin m × Fin (m + 1)` and Exact `c(m, n)` -/

section WitnessFamily

variable (m : ℕ)

/-- Core embedding `Fin m → Fin (m + 1)` and spectator index `Fin.last m`. -/
def core (i : Fin m) : Fin (m + 1) := i.castSucc
def spec : Fin (m + 1) := Fin.last m

lemma core_ne_spec (i : Fin m) : core m i ≠ spec m := Fin.castSucc_ne_last i
lemma core_injective : Function.Injective (core m) := Fin.castSucc_injective m

/-- Outer product helper `|x⟩⟨x|`. -/
def out (x : ι → ℂ) : M ι := vecMulVec x (star x)
lemma out_psd (x : ι → ℂ) : (out x).PosSemidef := posSemidef_vecMulVec_self_star x

/-- Perturbed antisymmetric vector `|w_{ij}⟩ = |i, j⟩ - |j, i⟩ + z |i, m⟩` on `Fin m × Fin (m+1)`. -/
def witVec (z : ℝ) (i j : Fin m) : Fin m × Fin (m + 1) → ℂ :=
  fun p =>
    (if p.1 = i ∧ p.2 = core m j then (1 : ℂ) else 0) -
    (if p.1 = j ∧ p.2 = core m i then (1 : ℂ) else 0) +
    (if p.1 = i ∧ p.2 = spec m then (z : ℂ) else 0)

/-- Unnormalized maximally entangled vector `∑_{i < m} |i, i⟩` on `Fin m × Fin (m + 1)`. -/
def phiVec : Fin m × Fin (m + 1) → ℂ :=
  fun p => if p.2 = core m p.1 then (1 : ℂ) else 0

/-- Universal dual witness `A_wit m z`, `B_wit m`, `H_wit m z = pt (A_wit m z) + B_wit m`. -/
def A_wit (z : ℝ) : M (Fin m × Fin (m + 1)) :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then out (witVec m z i j) else 0

def B_wit : M (Fin m × Fin (m + 1)) := out (phiVec m)

def H_wit (z : ℝ) : M (Fin m × Fin (m + 1)) :=
  partialTranspose (A_wit m z) + B_wit m

lemma A_wit_psd (z : ℝ) : (A_wit m z).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun i _ =>
    Matrix.posSemidef_sum Finset.univ fun j _ => ?_
  split_ifs
  · exact out_psd _
  · exact Matrix.PosSemidef.zero

lemma B_wit_psd : (B_wit m).PosSemidef := out_psd _

lemma H_wit_isHermitian (z : ℝ) : (H_wit m z).IsHermitian :=
  (partialTranspose_isHermitian (A_wit_psd m z).isHermitian).add (B_wit_psd m).isHermitian

/-- Exact Core–Core entries of `H_wit m z`: identically `δ_{(a, b), (c, d)}`. -/
lemma H_wit_core_core (z : ℝ) (a b c d : Fin m) :
    H_wit m z (a, core m b) (c, core m d) = if a = c ∧ b = d then 1 else 0 := by
  have hcs (x : Fin m) : core m x ≠ spec m := core_ne_spec m x
  have hB : B_wit m (a, core m b) (c, core m d) = if a = b ∧ c = d then 1 else 0 := by
    simp only [B_wit, out, vecMulVec_apply, Pi.star_apply, phiVec, (core_injective m).eq_iff]
    by_cases h1 : a = b <;> by_cases h2 : c = d
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  have hA : partialTranspose (A_wit m z) (a, core m b) (c, core m d) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then
        ((if a = i ∧ d = j then (1 : ℂ) else 0) - (if a = j ∧ d = i then 1 else 0)) *
        ((if c = i ∧ b = j then (1 : ℂ) else 0) - (if c = j ∧ b = i then 1 else 0))
      else 0 := by
    simp only [partialTranspose, A_wit, Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases hij : i < j
    · simp only [hij, ite_true, out, vecMulVec_apply, Pi.star_apply, witVec, hcs, and_false,
        ite_false, add_zero, (core_injective m).eq_iff]
      have hst (p q : Prop) [Decidable p] [Decidable q] :
          star ((if p then (1 : ℂ) else 0) - (if q then 1 else 0)) =
            (if p then 1 else 0) - (if q then 1 else 0) := by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
      rw [hst]
    · simp [hij]
  unfold H_wit
  rw [Matrix.add_apply, hA, hB]
  have hterm (i j : Fin m) (hij : i < j) :
      ((if a = i ∧ d = j then (1 : ℂ) else 0) - (if a = j ∧ d = i then 1 else 0)) *
      ((if c = i ∧ b = j then (1 : ℂ) else 0) - (if c = j ∧ b = i then 1 else 0)) =
      (if i = a ∧ j = d ∧ c = a ∧ b = d then 1 else 0) +
      (if i = d ∧ j = a ∧ c = a ∧ b = d then 1 else 0) -
      (if i = a ∧ j = d ∧ c = d ∧ b = a then 1 else 0) -
      (if i = d ∧ j = a ∧ c = d ∧ b = a then 1 else 0) := by
    have hne : i ≠ j := ne_of_lt hij
    by_cases h1 : a = i ∧ d = j
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases h3 : c = a ∧ b = d
      · obtain ⟨rfl, rfl⟩ := h3
        simp [hne, hne.symm]
      · by_cases h4 : c = d ∧ b = a
        · obtain ⟨rfl, rfl⟩ := h4
          simp [hne, hne.symm]
        · simp [h3, h4, hne, hne.symm]
    · by_cases h2 : a = j ∧ d = i
      · obtain ⟨rfl, rfl⟩ := h2
        by_cases h3 : c = d ∧ b = a
        · obtain ⟨rfl, rfl⟩ := h3
          simp [hne, hne.symm]
        · by_cases h4 : c = a ∧ b = d
          · obtain ⟨rfl, rfl⟩ := h4
            simp [hne, hne.symm]
          · simp [h3, h4, hne, hne.symm]
      · have p1 : ¬ (i = a ∧ j = d ∧ c = a ∧ b = d) := fun h => h1 ⟨h.1.symm, h.2.1.symm⟩
        have p2 : ¬ (i = d ∧ j = a ∧ c = a ∧ b = d) := fun h => h2 ⟨h.2.1.symm, h.1.symm⟩
        have p3 : ¬ (i = a ∧ j = d ∧ c = d ∧ b = a) := fun h => h1 ⟨h.1.symm, h.2.1.symm⟩
        have p4 : ¬ (i = d ∧ j = a ∧ c = d ∧ b = a) := fun h => h2 ⟨h.2.1.symm, h.1.symm⟩
        simp [h1, h2, p1, p2, p3, p4]
  have hA2 : (∑ i : Fin m, ∑ j : Fin m, if i < j then
        ((if a = i ∧ d = j then (1 : ℂ) else 0) - (if a = j ∧ d = i then 1 else 0)) *
        ((if c = i ∧ b = j then (1 : ℂ) else 0) - (if c = j ∧ b = i then 1 else 0))
      else 0) =
      (if a ≠ d ∧ c = a ∧ b = d then (1 : ℂ) else 0) -
      (if a ≠ d ∧ c = d ∧ b = a then (1 : ℂ) else 0) := by
    have hsum_single (x y : Fin m) (P : Prop) [Decidable P] :
        (∑ i : Fin m, ∑ j : Fin m, if i < j then (if i = x ∧ j = y ∧ P then (1 : ℂ) else 0) else 0) =
          if x < y ∧ P then 1 else 0 := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · by_cases hxy : x < y <;> by_cases hp : P <;> simp [hxy, hp]
        · intro j _ hj; by_cases hxj : x < j <;> simp [hxj, hj]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i < j <;> simp [hij, hi]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hrw : (∑ i : Fin m, ∑ j : Fin m, if i < j then
          ((if a = i ∧ d = j then (1 : ℂ) else 0) - (if a = j ∧ d = i then 1 else 0)) *
          ((if c = i ∧ b = j then (1 : ℂ) else 0) - (if c = j ∧ b = i then 1 else 0))
        else 0) =
        ∑ i : Fin m, ∑ j : Fin m, (
          (if i < j then (if i = a ∧ j = d ∧ c = a ∧ b = d then (1 : ℂ) else 0) else 0) +
          (if i < j then (if i = d ∧ j = a ∧ c = a ∧ b = d then (1 : ℂ) else 0) else 0) -
          (if i < j then (if i = a ∧ j = d ∧ c = d ∧ b = a then (1 : ℂ) else 0) else 0) -
          (if i < j then (if i = d ∧ j = a ∧ c = d ∧ b = a then (1 : ℂ) else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i < j
      · simp only [hij, ite_true]; exact hterm i j hij
      · simp [hij]
    rw [hrw]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_single]
    rcases lt_trichotomy a d with had | rfl | hda
    · have hne : a ≠ d := ne_of_lt had
      have hnot : ¬ d < a := not_lt_of_gt had
      by_cases hca : c = a <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> by_cases hba : b = a <;>
        simp [had, hne, hnot, hca, hbd, hcd, hba]
    · simp
    · have hne : a ≠ d := ne_of_gt hda
      have hnot : ¬ a < d := not_lt_of_gt hda
      by_cases hca : c = a <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> by_cases hba : b = a <;>
        simp [hda, hne, hnot, hca, hbd, hcd, hba]
  rw [hA2]
  by_cases had : a = d
  · subst had
    by_cases hac : a = c <;> by_cases hba : b = a
    · subst hac; subst hba; simp
    · subst hac; simp [hba, Ne.symm hba]
    · subst hba; simp [hac, Ne.symm hac]
    · simp [hac, Ne.symm hac, hba, Ne.symm hba]
  · by_cases hac : a = c <;> by_cases hbd : b = d
    · subst hac; subst hbd
      simp [had]
    · subst hac
      by_cases hab : a = b
      · subst hab; simp [had]
      · simp [had, hbd, hab]
    · subst hbd
      by_cases hcd : c = b
      · subst hcd; simp [had, Ne.symm hac]
      · simp [had, hac, Ne.symm hac, hcd]
    · by_cases hcd : c = d <;> by_cases hba : b = a
      · subst hcd; subst hba; simp [had, Ne.symm hac]
      · subst hcd; simp [had, Ne.symm hac, hbd, hba, Ne.symm hba]
      · subst hba; simp [had, hac, Ne.symm hac, hcd]
      · simp [had, hac, Ne.symm hac, hbd, hcd, hba, Ne.symm hba]

/-- Exact Spec–Spec entries of `H_wit m z`: diagonal with entry `(m - 1 - a.val) * z^2`. -/
lemma H_wit_spec_spec (z : ℝ) (a c : Fin m) :
    H_wit m z (a, spec m) (c, spec m) =
      if a = c then (((m - 1 - a.val : ℕ) : ℝ) * z ^ 2 : ℂ) else 0 := by
  have hsc (x : Fin m) : spec m ≠ core m x := (core_ne_spec m x).symm
  have hB : B_wit m (a, spec m) (c, spec m) = 0 := by
    simp [B_wit, out, vecMulVec_apply, phiVec, hsc]
  unfold H_wit
  rw [Matrix.add_apply, hB, add_zero]
  simp only [partialTranspose, A_wit, Matrix.sum_apply]
  have hterm (i j : Fin m) :
      (if i < j then out (witVec m z i j) else 0) (a, spec m) (c, spec m) =
        if i = a ∧ c = a ∧ a < j then ((z ^ 2 : ℝ) : ℂ) else 0 := by
    by_cases hij : i < j
    · simp only [hij, ite_true, out, vecMulVec_apply, Pi.star_apply, witVec, hsc, and_false,
        ite_false, sub_zero, zero_add]
      by_cases hia : i = a <;> by_cases hca : c = a
      · subst hia; subst hca; simp [hij, sq]
      · subst hia; simp [hca]
      · subst hca; simp [hia, Ne.symm hia]
      · simp [hia, Ne.symm hia, hca]
    · simp only [hij, ite_false, Matrix.zero_apply]
      have hnot : ¬ (i = a ∧ c = a ∧ a < j) := by
        rintro ⟨rfl, rfl, haj⟩; exact hij haj
      simp [hnot]
  simp_rw [hterm]
  by_cases hac : a = c
  · subst hac
    rw [show (if a = a then (((m - 1 - a.val : ℕ) : ℝ) * z ^ 2 : ℂ) else 0) =
        (((m - 1 - a.val : ℕ) : ℝ) * z ^ 2 : ℂ) by simp, Finset.sum_eq_single a]
    · have hcard : (Finset.univ.filter (fun j : Fin m => a < j)).card = m - 1 - a.val := by
        have hbij : (Finset.univ.filter (fun j : Fin m => a < j)).card =
            (Finset.Ioo a.val m).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_Ioo] at hk
            refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hk.1
        rw [hbij, Nat.card_Ioo]
        omega
      simp only [true_and]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast; ring
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [show (if a = c then (((m - 1 - a.val : ℕ) : ℝ) * z ^ 2 : ℂ) else 0) = 0 by simp [hac],
      Finset.sum_eq_zero]
    intro i _
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hac]

/-- Exact Spec–Core entries of `H_wit m z`. -/
lemma H_wit_spec_core (z : ℝ) (a c d : Fin m) :
    H_wit m z (a, spec m) (c, core m d) =
      (if a = c ∧ c < d then (z : ℂ) else 0) - (if c = d ∧ c < a then (z : ℂ) else 0) := by
  have hsc (x : Fin m) : spec m ≠ core m x := (core_ne_spec m x).symm
  have hcs (x : Fin m) : core m x ≠ spec m := core_ne_spec m x
  have hB : B_wit m (a, spec m) (c, core m d) = 0 := by
    simp [B_wit, out, vecMulVec_apply, phiVec, hsc]
  unfold H_wit
  rw [Matrix.add_apply, hB, add_zero]
  simp only [partialTranspose, A_wit, Matrix.sum_apply]
  have hterm (i j : Fin m) :
      (if i < j then out (witVec m z i j) else 0) (a, core m d) (c, spec m) =
        (if i = c ∧ j = d ∧ a = c ∧ c < d then (z : ℂ) else 0) -
        (if i = c ∧ j = a ∧ c = d ∧ c < a then (z : ℂ) else 0) := by
    by_cases hij : i < j
    · simp only [hij, ite_true, out, vecMulVec_apply, Pi.star_apply, witVec, hcs, hsc,
        and_false, ite_false, add_zero, sub_zero, zero_add, (core_injective m).eq_iff,
        Complex.star_def]
      have hne : i ≠ j := ne_of_lt hij
      by_cases hci : i = c
      · subst hci
        by_cases h1 : a = i ∧ d = j
        · obtain ⟨rfl, rfl⟩ := h1
          simp [hij, hne]
        · by_cases h2 : a = j ∧ d = i
          · obtain ⟨rfl, rfl⟩ := h2
            simp [hij, hne, hne.symm]
          · have h3 : ¬ (j = d ∧ a = i ∧ i < d) := by
              rintro ⟨rfl, rfl, _⟩; exact h1 ⟨rfl, rfl⟩
            have h4 : ¬ (j = a ∧ i = d ∧ i < a) := by
              rintro ⟨rfl, rfl, _⟩; exact h2 ⟨rfl, rfl⟩
            simp [h1, h2, h3, h4]
      · simp [hci, Ne.symm hci]
    · simp only [hij, ite_false, Matrix.zero_apply]
      have h1 : ¬ (i = c ∧ j = d ∧ a = c ∧ c < d) := by
        rintro ⟨rfl, rfl, _, hlt⟩; exact hij hlt
      have h2 : ¬ (i = c ∧ j = a ∧ c = d ∧ c < a) := by
        rintro ⟨rfl, rfl, _, hlt⟩; exact hij hlt
      simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have s1 : (∑ i : Fin m, ∑ j : Fin m, if i = c ∧ j = d ∧ a = c ∧ c < d then (z : ℂ) else 0) =
      if a = c ∧ c < d then (z : ℂ) else 0 := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single d]
      · simp
      · intro j _ hj; simp [hj]
      · intro hd; exact absurd (Finset.mem_univ _) hd
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have s2 : (∑ i : Fin m, ∑ j : Fin m, if i = c ∧ j = a ∧ c = d ∧ c < a then (z : ℂ) else 0) =
      if c = d ∧ c < a then (z : ℂ) else 0 := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hj; simp [hj]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [s1, s2]

/-- Helper: in any PSD matrix, a zero diagonal entry forces the entire row and column to vanish. -/
lemma psd_eq_zero_of_diag_zero {A : M ι} (hA : A.PosSemidef) {x : ι} (hx : A x x = 0) (y : ι) :
    A x y = 0 ∧ A y x = 0 := by
  have hmul : A *ᵥ Pi.single x (1 : ℂ) = 0 := by
    rw [← hA.dotProduct_mulVec_zero_iff]
    simp [dotProduct, mulVec, Pi.single_apply, hx]
  have hyx : A y x = 0 := by
    have h := congrFun hmul y
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  have hxy : A x y = 0 := by
    have := hA.isHermitian.apply x y
    rw [hyx, star_zero] at this
    exact this.symm
  exact ⟨hxy, hyx⟩

lemma psd_diag_re_nonneg {A : M ι} (hA : A.PosSemidef) (x : ι) : 0 ≤ (A x x).re := by
  have h := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (Pi.single x 1))).1
  simpa [dotProduct, mulVec, Pi.single_apply] using h

lemma psd_diag_eq_zero_of_re_zero {A : M ι} (hA : A.PosSemidef) {x : ι} (hx : (A x x).re = 0) :
    A x x = 0 := by
  have h := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (Pi.single x 1))
  have hs : star (Pi.single x (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single x (1 : ℂ) = A x x := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hs] at h
  exact Complex.ext hx h.2.symm

/-- **Descending-Induction Uniqueness Theorem (All `m ≥ 2`):**
Every decomposable representation `pt P + Q = H_wit m z` (`P, Q ≥ 0`, `z > 0`) forces
`⟨Φ_m | Q | Φ_m⟩ = m`, hence `H_wit m z ∉ decomposableCone (Fin m) (Fin (m+1)) t` for every `t < m`. -/
theorem H_wit_not_mem_decomposableCone (hm : 2 ≤ m) {z : ℝ} (hz : 0 < z) {t : ℝ} (ht : t < m) :
    (H_wit m z : (Fin m × Fin (m + 1)) → (Fin m × Fin (m + 1)) → ℂ) ∉
      decomposableCone (Fin m) (Fin (m + 1)) t := by
  rintro ⟨P, Q, hP, hQ, hQt, hEq⟩
  have hPQ (p q : Fin m × Fin (m + 1)) : partialTranspose P p q + Q p q = H_wit m z p q :=
    congrFun (congrFun hEq p) q
  -- Step 1: Descending induction on `r = m - 1 - k.val` proving `Q (k, spec) (k, spec) = 0`
  -- AND `P *ᵥ (z • u_k + e_{k, spec}) = 0`.
  let u_vec (k : Fin m) : Fin m × Fin (m + 1) → ℂ :=
    fun p => if k < p.1 ∧ p.2 = core m k then 1 else 0
  let x_vec (k : Fin m) : Fin m × Fin (m + 1) → ℂ := Pi.single (k, spec m) 1
  have hSpec : ∀ r : ℕ, ∀ k : Fin m, m - 1 - k.val = r →
      Q (k, spec m) (k, spec m) = 0 ∧
      P *ᵥ ((z : ℂ) • u_vec k + x_vec k) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro k hkr
      have hcard : (Finset.univ.filter (fun j : Fin m => k < j)).card = r := by
        have hbij : (Finset.univ.filter (fun j : Fin m => k < j)).card =
            (Finset.Ioo k.val m).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro a ha; rw [Finset.mem_Ioo] at ha
            refine ⟨⟨a, ha.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ha.1
        rw [hbij, Nat.card_Ioo]; omega
      -- For every `j > k`, IH gives `Q (j, spec) (j, spec) = 0`, hence `P (j, core k) (k, spec) = -z`.
      have hP_off (j : Fin m) (hkj : k < j) : P (j, core m k) (k, spec m) = -(z : ℂ) := by
        have hrj : m - 1 - j.val < r := by omega
        have hQj0 : Q (j, spec m) (j, spec m) = 0 := (ih _ hrj j rfl).1
        have hQjk : Q (j, spec m) (k, core m k) = 0 := (psd_eq_zero_of_diag_zero hQ hQj0 _).1
        have h1 := hPQ (j, spec m) (k, core m k)
        rw [hQjk, add_zero, H_wit_spec_core] at h1
        have hne : j ≠ k := ne_of_gt hkj
        simp only [hne, false_and, ite_false, true_and, hkj, ite_true, zero_sub] at h1
        exact h1
      -- Quadratic form of `P` on `w = z • u_vec k + x_vec k`
      let w : Fin m × Fin (m + 1) → ℂ := (z : ℂ) • u_vec k + x_vec k
      have hw_nonneg : 0 ≤ (star w ⬝ᵥ P *ᵥ w).re :=
        (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg w)).1
      -- Compute each piece of `star w ⬝ᵥ P *ᵥ w`
      have hux : star (u_vec k) ⬝ᵥ P *ᵥ x_vec k = -((r : ℝ) : ℂ) * (z : ℂ) := by
        have hmv (p : Fin m × Fin (m + 1)) : (P *ᵥ x_vec k) p = P p (k, spec m) := by
          simp [x_vec, mulVec, dotProduct, Pi.single_apply]
        simp only [dotProduct, hmv, Pi.star_apply, u_vec, Fintype.sum_prod_type]
        have hsum : (∑ a : Fin m, ∑ b : Fin (m + 1),
              star (if k < a ∧ b = core m k then (1 : ℂ) else 0) * P (a, b) (k, spec m)) =
            ∑ a ∈ Finset.univ.filter (fun j : Fin m => k < j), P (a, core m k) (k, spec m) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single (core m k)]
          · by_cases hka : k < a <;> simp [hka]
          · intro b _ hb; simp [hb]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hsum]
        have hcongr : (∑ a ∈ Finset.univ.filter (fun j : Fin m => k < j), P (a, core m k) (k, spec m)) =
            ∑ _a ∈ Finset.univ.filter (fun j : Fin m => k < j), (-(z : ℂ)) := by
          apply Finset.sum_congr rfl; intro a ha
          exact hP_off a (Finset.mem_filter.mp ha).2
        rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      have hxu : star (x_vec k) ⬝ᵥ P *ᵥ u_vec k = -((r : ℝ) : ℂ) * (z : ℂ) := by
        have hc : star (star (u_vec k) ⬝ᵥ P *ᵥ x_vec k) = star (x_vec k) ⬝ᵥ P *ᵥ u_vec k := by
          simp only [dotProduct, mulVec, star_sum, star_mul, Pi.star_apply, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hP.isHermitian.apply i j]; ring
        rw [← hc, hux]; simp
      have hxx : star (x_vec k) ⬝ᵥ P *ᵥ x_vec k =
          (((r : ℝ) * z ^ 2 : ℝ) : ℂ) - Q (k, spec m) (k, spec m) := by
        have h1 : star (x_vec k) ⬝ᵥ P *ᵥ x_vec k = P (k, spec m) (k, spec m) := by
          simp [x_vec, dotProduct, mulVec, Pi.single_apply]
        have h2 := hPQ (k, spec m) (k, spec m)
        rw [H_wit_spec_spec] at h2
        simp only [ite_true, hkr, partialTranspose] at h2
        push_cast at h2 ⊢
        rw [h1, ← h2]; ring
      -- Crucial step: on `u_vec k`, every term has the SAME second index `core m k`, so
      -- `⟨u_vec k | P | u_vec k⟩ = ⟨u_vec k | pt P | u_vec k⟩ = r - ⟨u_vec k | Q | u_vec k⟩`!
      have huu : star (u_vec k) ⬝ᵥ P *ᵥ u_vec k =
          ((r : ℝ) : ℂ) - star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k := by
        have hpt_eq : star (u_vec k) ⬝ᵥ P *ᵥ u_vec k =
            star (u_vec k) ⬝ᵥ (partialTranspose P) *ᵥ u_vec k := by
          simp only [dotProduct, mulVec, Pi.star_apply, u_vec, Finset.mul_sum, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _
          by_cases h1 : k < a ∧ b = core m k <;> by_cases h2 : k < c ∧ d = core m k
          · obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2
            simp [partialTranspose]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        have hH_eval : star (u_vec k) ⬝ᵥ (H_wit m z) *ᵥ u_vec k = ((r : ℝ) : ℂ) := by
          simp only [dotProduct, mulVec, Pi.star_apply, u_vec, Finset.mul_sum, Fintype.sum_prod_type]
          have h1 : (∑ a : Fin m, ∑ b : Fin (m + 1), ∑ c : Fin m, ∑ d : Fin (m + 1),
                star (if k < a ∧ b = core m k then (1 : ℂ) else 0) *
                  (H_wit m z (a, b) (c, d) * (if k < c ∧ d = core m k then 1 else 0))) =
              ∑ a ∈ Finset.univ.filter (fun j : Fin m => k < j),
                ∑ c ∈ Finset.univ.filter (fun j : Fin m => k < j),
                  H_wit m z (a, core m k) (c, core m k) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single (core m k)]
            · by_cases hka : k < a
              · simp only [hka, true_and, ite_true, star_one, one_mul]
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro c _
                rw [Finset.sum_eq_single (core m k)]
                · by_cases hkc : k < c <;> simp [hkc]
                · intro d _ hd; simp [hd]
                · intro hc; exact absurd (Finset.mem_univ _) hc
              · simp [hka]
            · intro b _ hb; simp [hb]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [h1]
          have h2 : (∑ a ∈ Finset.univ.filter (fun j : Fin m => k < j),
                ∑ c ∈ Finset.univ.filter (fun j : Fin m => k < j),
                  H_wit m z (a, core m k) (c, core m k)) =
              ∑ _a ∈ Finset.univ.filter (fun j : Fin m => k < j), (1 : ℂ) := by
            apply Finset.sum_congr rfl; intro a ha
            rw [Finset.sum_eq_single a]
            · rw [H_wit_core_core]; simp
            · intro c _ hca; rw [H_wit_core_core]; simp [Ne.symm hca]
            · intro hna; exact absurd ha hna
          rw [h2, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          push_cast; rfl
        have hadd : star (u_vec k) ⬝ᵥ (partialTranspose P) *ᵥ u_vec k +
            star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k = star (u_vec k) ⬝ᵥ (H_wit m z) *ᵥ u_vec k := by
          have he : partialTranspose P + Q = H_wit m z := by ext p q; exact hPQ p q
          rw [← he, Matrix.add_mulVec, dotProduct_add]
        rw [hpt_eq, ← hH_eval, ← hadd]; ring
      have hw_expand : star w ⬝ᵥ P *ᵥ w =
          -(Q (k, spec m) (k, spec m)) - ((z ^ 2 : ℝ) : ℂ) * (star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k) := by
        have hst : star w = (z : ℂ) • star (u_vec k) + star (x_vec k) := by
          ext p; simp [w]
        rw [hst, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, huu, hux, hxu, hxx]
        push_cast; ring
      rw [hw_expand] at hw_nonneg
      have hQu_nn : 0 ≤ (star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k).re :=
        (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (u_vec k))).1
      have hQx_nn : 0 ≤ (Q (k, spec m) (k, spec m)).re := psd_diag_re_nonneg hQ _
      have hre_exp : (-(Q (k, spec m) (k, spec m)) -
          ((z ^ 2 : ℝ) : ℂ) * (star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k)).re =
          -(Q (k, spec m) (k, spec m)).re - z ^ 2 * (star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k).re := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_exp] at hw_nonneg
      have hz2 : 0 < z ^ 2 := by positivity
      have hQx_re0 : (Q (k, spec m) (k, spec m)).re = 0 := by nlinarith
      have hQu_re0 : (star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k).re = 0 := by nlinarith
      have hQx0 : Q (k, spec m) (k, spec m) = 0 := psd_diag_eq_zero_of_re_zero hQ hQx_re0
      have hQu0 : star (u_vec k) ⬝ᵥ Q *ᵥ u_vec k = 0 := by
        have h := Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (u_vec k))
        exact Complex.ext hQu_re0 h.2.symm
      have hw0 : star w ⬝ᵥ P *ᵥ w = 0 := by rw [hw_expand, hQx0, hQu0]; simp
      exact ⟨hQx0, hP.dotProduct_mulVec_zero_iff.mp hw0⟩
  -- Step 2: Descending induction proving `Q (k, core j) (k, core j) = 0`,
  -- `Q (j, core k) (j, core k) = 0`, and `P (k, core j) (j, core k) = -1` for all `k < j`.
  have hCore : ∀ r : ℕ, ∀ k : Fin m, m - 1 - k.val = r →
      ∀ j : Fin m, k < j →
        Q (k, core m j) (k, core m j) = 0 ∧
        Q (j, core m k) (j, core m k) = 0 ∧
        P (k, core m j) (j, core m k) = -1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro k hkr j hkj
      -- First: for every `j' > k` with `j' ≠ j`, `P (k, core j) (j', core k) = 0`.
      have hP_zero (j' : Fin m) (hkj' : k < j') (hne : j' ≠ j) :
          P (k, core m j) (j', core m k) = 0 := by
        have hQjj' : Q (j', core m j) (j', core m j) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (ih _ (by omega) j' rfl j hlt).1
          · exact (ih _ (by omega) j rfl j' hgt).2.1
        have hQ_off : Q (k, core m k) (j', core m j) = 0 :=
          (psd_eq_zero_of_diag_zero hQ hQjj' _).2
        have h1 := hPQ (k, core m k) (j', core m j)
        rw [hQ_off, add_zero, H_wit_core_core] at h1
        have hk_ne : k ≠ j' := ne_of_lt hkj'
        simp only [hk_ne, false_and, ite_false] at h1
        exact h1
      -- Second: evaluate `(P *ᵥ (z • u_vec k + x_vec k)) (k, core j) = 0`!
      have hP_ker := congrFun (hSpec r k hkr).2 (k, core m j)
      have hP_spec : P (k, core m j) (k, spec m) = (z : ℂ) := by
        have hQk0 : Q (k, spec m) (k, spec m) = 0 := (hSpec r k hkr).1
        have hQ_off : Q (k, spec m) (k, core m j) = 0 :=
          (psd_eq_zero_of_diag_zero hQ hQk0 _).1
        have h1 := hPQ (k, spec m) (k, core m j)
        rw [hQ_off, add_zero, H_wit_spec_core] at h1
        have hnot : ¬ k < k := lt_irrefl k
        simp only [true_and, hkj, ite_true, hnot, and_false, ite_false, sub_zero] at h1
        exact h1
      have hmv_eval : (P *ᵥ ((z : ℂ) • u_vec k + x_vec k)) (k, core m j) =
          (z : ℂ) * P (k, core m j) (j, core m k) + (z : ℂ) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hx_eval : (P *ᵥ x_vec k) (k, core m j) = (z : ℂ) := by
          simp only [x_vec, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact hP_spec
        have hu_eval : (P *ᵥ u_vec k) (k, core m j) = P (k, core m j) (j, core m k) := by
          simp only [mulVec, dotProduct, u_vec, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single (core m k)]
            · simp [hkj]
            · intro b _ hb; simp [hb]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · intro j' _ hj'
            rw [Finset.sum_eq_single (core m k)]
            · by_cases hkj' : k < j'
              · simp [hkj', hP_zero j' hkj' hj']
              · simp [hkj']
            · intro b _ hb; simp [hb]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · intro hj; exact absurd (Finset.mem_univ _) hj
        rw [hu_eval, hx_eval]
      rw [hmv_eval, Pi.zero_apply] at hP_ker
      have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
      have hP_neg1 : P (k, core m j) (j, core m k) = -1 := by
        have h1 : (z : ℂ) * (P (k, core m j) (j, core m k) + 1) = 0 := by linear_combination hP_ker
        have h2 : P (k, core m j) (j, core m k) + 1 = 0 := (mul_eq_zero.mp h1).resolve_left hzc
        linear_combination h2
      -- Third: test `⟨e_{k, j} + e_{j, k} | P | e_{k, j} + e_{j, k}⟩ ≥ 0`!
      have hP_neg1' : P (j, core m k) (k, core m j) = -1 := by
        have := hP.isHermitian.apply (j, core m k) (k, core m j)
        rw [hP_neg1, star_neg, star_one] at this; exact this.symm
      let v2 : Fin m × Fin (m + 1) → ℂ := Pi.single (k, core m j) 1 + Pi.single (j, core m k) 1
      have hv2 := (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v2)).1
      have hv2_calc : star v2 ⬝ᵥ P *ᵥ v2 =
          P (k, core m j) (k, core m j) + P (j, core m k) (j, core m k) - 2 := by
        have hmv (p : Fin m × Fin (m + 1)) : (P *ᵥ v2) p =
            P p (k, core m j) + P p (j, core m k) := by
          simp [v2, mulVec, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib]
        have hst (p : Fin m × Fin (m + 1)) : star v2 p =
            (if p = (k, core m j) then (1 : ℂ) else 0) + (if p = (j, core m k) then 1 else 0) := by
          simp [v2, Pi.single_apply]
        simp only [dotProduct, hst, hmv, add_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hP_neg1, hP_neg1']; ring
      rw [hv2_calc] at hv2
      have hdiag1 := hPQ (k, core m j) (k, core m j)
      have hdiag2 := hPQ (j, core m k) (j, core m k)
      rw [H_wit_core_core] at hdiag1 hdiag2
      simp only [and_self, ite_true] at hdiag1 hdiag2
      have hre1 : (P (k, core m j) (k, core m j)).re = 1 - (Q (k, core m j) (k, core m j)).re := by
        have h := congrArg Complex.re hdiag1
        simp only [partialTranspose, Complex.add_re, Complex.one_re] at h; linarith
      have hre2 : (P (j, core m k) (j, core m k)).re = 1 - (Q (j, core m k) (j, core m k)).re := by
        have h := congrArg Complex.re hdiag2
        simp only [partialTranspose, Complex.add_re, Complex.one_re] at h; linarith
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat] at hv2
      have hQ1_nn : 0 ≤ (Q (k, core m j) (k, core m j)).re := psd_diag_re_nonneg hQ _
      have hQ2_nn : 0 ≤ (Q (j, core m k) (j, core m k)).re := psd_diag_re_nonneg hQ _
      have hQ1_0 : Q (k, core m j) (k, core m j) = 0 :=
        psd_diag_eq_zero_of_re_zero hQ (by linarith)
      have hQ2_0 : Q (j, core m k) (j, core m k) = 0 :=
        psd_diag_eq_zero_of_re_zero hQ (by linarith)
      exact ⟨hQ1_0, hQ2_0, hP_neg1⟩
  -- Step 3: Conclude `Q (i, core i) (j, core j) = 1` for ALL `i, j : Fin m`!
  have hQ_off_ii (i j : Fin m) (hij : i ≠ j) : Q (i, core m i) (j, core m j) = 1 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hPij : P (i, core m j) (j, core m i) = -1 := (hCore _ i rfl j hlt).2.2
      have h1 := hPQ (i, core m i) (j, core m j)
      rw [H_wit_core_core] at h1
      simp only [hij, false_and, ite_false] at h1
      change P (i, core m j) (j, core m i) + Q (i, core m i) (j, core m j) = 0 at h1
      rw [hPij] at h1; linear_combination h1
    · have hPji : P (j, core m i) (i, core m j) = -1 := (hCore _ j rfl i hgt).2.2
      have h1 := hPQ (j, core m j) (i, core m i)
      rw [H_wit_core_core] at h1
      simp only [hij.symm, false_and, ite_false] at h1
      change P (j, core m i) (i, core m j) + Q (j, core m j) (i, core m i) = 0 at h1
      rw [hPji] at h1
      have hQji : Q (j, core m j) (i, core m i) = 1 := by linear_combination h1
      have hH := hQ.isHermitian.apply (i, core m i) (j, core m j)
      rw [hQji, star_one] at hH; exact hH.symm
  have hQ_diag_ii (i : Fin m) : Q (i, core m i) (i, core m i) = 1 := by
    obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    let v3 : Fin m × Fin (m + 1) → ℂ := Pi.single (i, core m i) 1 - Pi.single (j, core m j) 1
    have hv3 := (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg v3)).1
    have hv3_calc : star v3 ⬝ᵥ Q *ᵥ v3 =
        Q (i, core m i) (i, core m i) + Q (j, core m j) (j, core m j) - 2 := by
      have hmv (p : Fin m × Fin (m + 1)) : (Q *ᵥ v3) p =
          Q p (i, core m i) - Q p (j, core m j) := by
        simp [v3, mulVec, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      have hst (p : Fin m × Fin (m + 1)) : star v3 p =
          (if p = (i, core m i) then (1 : ℂ) else 0) - (if p = (j, core m j) then 1 else 0) := by
        simp [v3, Pi.single_apply]
      simp only [dotProduct, hst, hmv, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hQ_off_ii i j hij, hQ_off_ii j i hij.symm]; ring
    rw [hv3_calc] at hv3
    have hd1 := hPQ (i, core m i) (i, core m i)
    have hd2 := hPQ (j, core m j) (j, core m j)
    rw [H_wit_core_core] at hd1 hd2
    simp only [and_self, ite_true] at hd1 hd2
    have hre1 : (Q (i, core m i) (i, core m i)).re = 1 - (P (i, core m i) (i, core m i)).re := by
      have h := congrArg Complex.re hd1
      simp only [partialTranspose, Complex.add_re, Complex.one_re] at h; linarith
    have hre2 : (Q (j, core m j) (j, core m j)).re = 1 - (P (j, core m j) (j, core m j)).re := by
      have h := congrArg Complex.re hd2
      simp only [partialTranspose, Complex.add_re, Complex.one_re] at h; linarith
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat] at hv3
    have hP1_nn : 0 ≤ (P (i, core m i) (i, core m i)).re := psd_diag_re_nonneg hP _
    have hP2_nn : 0 ≤ (P (j, core m j) (j, core m j)).re := psd_diag_re_nonneg hP _
    have hP1_0 : P (i, core m i) (i, core m i) = 0 :=
      psd_diag_eq_zero_of_re_zero hP (by linarith)
    change P (i, core m i) (i, core m i) + Q (i, core m i) (i, core m i) = 1 at hd1
    rw [hP1_0, zero_add] at hd1; exact hd1
  have hQ_all (i j : Fin m) : Q (i, core m i) (j, core m j) = 1 := by
    by_cases h : i = j
    · subst h; exact hQ_diag_ii i
    · exact hQ_off_ii i j h
  -- Step 4: Evaluate `0 ≤ ⟨phiVec | t • 1 - Q | phiVec⟩ = m * (t - m)`, contradicting `t < m`!
  have hphi := (Complex.nonneg_iff.mp (hQt.dotProduct_mulVec_nonneg (phiVec m))).1
  have hphi_Q : star (phiVec m) ⬝ᵥ Q *ᵥ (phiVec m) = ((m * m : ℕ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, phiVec, Finset.mul_sum, Fintype.sum_prod_type]
    have h1 : (∑ a : Fin m, ∑ b : Fin (m + 1), ∑ c : Fin m, ∑ d : Fin (m + 1),
          star (if b = core m a then (1 : ℂ) else 0) *
            (Q (a, b) (c, d) * (if d = core m c then 1 else 0))) =
        ∑ a : Fin m, ∑ c : Fin m, Q (a, core m a) (c, core m c) := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single (core m a)]
      · simp only [ite_true, star_one, one_mul]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_eq_single (core m c)]
        · simp
        · intro d _ hd; simp [hd]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro b _ hb; simp [hb]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [h1]
    simp only [hQ_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_mul]
  have hphi_1 : star (phiVec m) ⬝ᵥ (phiVec m) = (m : ℂ) := by
    simp only [dotProduct, Pi.star_apply, phiVec, Fintype.sum_prod_type]
    have h1 : (∑ a : Fin m, ∑ b : Fin (m + 1),
          star (if b = core m a then (1 : ℂ) else 0) * (if b = core m a then 1 else 0)) =
        ∑ _a : Fin m, (1 : ℂ) := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single (core m a)]
      · simp
      · intro b _ hb; simp [hb]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [h1]; simp
  have hphi_calc : star (phiVec m) ⬝ᵥ (t • (1 : M (Fin m × Fin (m + 1))) - Q) *ᵥ (phiVec m) =
      (t : ℂ) * (m : ℂ) - ((m * m : ℕ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, hphi_1, hphi_Q]
    simp [Complex.real_smul]
  rw [hphi_calc] at hphi
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Nat.cast_mul] at hphi
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  nlinarith

/-- Elementary spectral-width bounds for `H_wit m z`:
`l • 1 + H_wit m z ≥ 0` and `(w - l) • 1 - H_wit m z ≥ 0` with `l = 4 m^2 z` and
`w = 1 + 8 m^2 z + m^2 z^2`. -/
theorem H_wit_width_bounds {z : ℝ} (hz : 0 ≤ z) :
    let l : ℝ := 4 * (m : ℝ) ^ 2 * z
    let w : ℝ := 1 + 8 * (m : ℝ) ^ 2 * z + (m : ℝ) ^ 2 * z ^ 2
    (l • (1 : M (Fin m × Fin (m + 1))) + H_wit m z).PosSemidef ∧
    ((w - l) • (1 : M (Fin m × Fin (m + 1))) - H_wit m z).PosSemidef := by
  dsimp only
  -- Express `H_wit m z` explicitly as `H₀ + D_spec + D_cross`
  let H₀ : M (Fin m × Fin (m + 1)) :=
    diagonal fun p => if p.2 = spec m then (0 : ℂ) else 1
  let Dspec : M (Fin m × Fin (m + 1)) :=
    diagonal fun p => if p.2 = spec m then (((m - 1 - p.1.val : ℕ) : ℝ) * z ^ 2 : ℂ) else 0
  let E (p : Fin m × Fin (m + 1)) : M (Fin m × Fin (m + 1)) := out (Pi.single p 1)
  let crossP (p q : Fin m × Fin (m + 1)) : M (Fin m × Fin (m + 1)) :=
    vecMulVec (Pi.single p 1) (star (Pi.single q 1)) +
    vecMulVec (Pi.single q 1) (star (Pi.single p 1))
  let Dcross : M (Fin m × Fin (m + 1)) :=
    ∑ i : Fin m, ∑ j : Fin m, if i < j then
      z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
    else 0
  have hH_decomp : H_wit m z = H₀ + Dspec + Dcross := by
    have hE_cross (p q r s : Fin m × Fin (m + 1)) :
        crossP p q r s = (if r = p ∧ s = q then (1 : ℂ) else 0) +
          (if r = q ∧ s = p then (1 : ℂ) else 0) := by
      simp only [crossP, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      congr 1
      · by_cases h1 : r = p <;> by_cases h2 : s = q <;> simp [h1, h2]
      · by_cases h3 : r = q <;> by_cases h4 : s = p <;> simp [h3, h4]
    have hcs (x : Fin m) : core m x ≠ spec m := core_ne_spec m x
    have hsc (x : Fin m) : spec m ≠ core m x := (core_ne_spec m x).symm
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, H₀, Dspec, Dcross, diagonal_apply, Matrix.sum_apply]
    rcases Fin.lastCases (motive := fun x => x = spec m ∨ ∃ x', x = core m x')
        (Or.inl rfl) (fun x' => Or.inr ⟨x', rfl⟩) b with rfl | ⟨b', rfl⟩ <;>
      rcases Fin.lastCases (motive := fun x => x = spec m ∨ ∃ x', x = core m x')
        (Or.inl rfl) (fun x' => Or.inr ⟨x', rfl⟩) d with rfl | ⟨d', rfl⟩
    · -- (spec, spec)
      rw [H_wit_spec_spec]
      have hDc : (∑ i : Fin m, ∑ j : Fin m, (if i < j then
            z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
          else 0) (a, spec m) (c, spec m)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        by_cases hij : i < j
        · simp [hij, hE_cross, hsc]
        · simp [hij]
      rw [hDc]; by_cases hac : a = c <;> simp [hac]
    · -- (spec, core d')
      rw [H_wit_spec_core]
      have hne : (a, spec m) ≠ (c, core m d') := fun h => hsc d' (congrArg Prod.snd h)
      simp only [hne, ite_false, zero_add]
      have hDc : (∑ i : Fin m, ∑ j : Fin m, (if i < j then
            z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
          else 0) (a, spec m) (c, core m d')) =
          (if a = c ∧ c < d' then (z : ℂ) else 0) - (if c = d' ∧ c < a then (z : ℂ) else 0) := by
        have hterm (i j : Fin m) :
            (if i < j then
              z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
            else 0) (a, spec m) (c, core m d') =
            (if i = c ∧ j = d' ∧ a = c ∧ c < d' then (z : ℂ) else 0) -
            (if i = c ∧ j = a ∧ c = d' ∧ c < a then (z : ℂ) else 0) := by
          by_cases hij : i < j
          · simp only [hij, ite_true, Matrix.sub_apply, Matrix.smul_apply, hE_cross,
              Complex.real_smul, Prod.mk.injEq, hsc, hcs, (core_injective m).eq_iff,
              and_false, and_true, ite_false, add_zero]
            have hneij : i ≠ j := ne_of_lt hij
            by_cases h1 : a = i ∧ c = i ∧ d' = j
            · obtain ⟨rfl, rfl, rfl⟩ := h1
              simp [hij, hneij]
            · by_cases h2 : a = j ∧ c = i ∧ d' = i
              · obtain ⟨rfl, rfl, rfl⟩ := h2
                simp [hij, hneij, hneij.symm]
              · have h1' : ¬ (a = i ∧ (c = i ∧ d' = j)) := fun h => h1 ⟨h.1, h.2.1, h.2.2⟩
                have h2' : ¬ (a = j ∧ (c = i ∧ d' = i)) := fun h => h2 ⟨h.1, h.2.1, h.2.2⟩
                have h3 : ¬ (i = c ∧ j = d' ∧ a = c ∧ c < d') := by
                  rintro ⟨rfl, rfl, rfl, _⟩; exact h1 ⟨rfl, rfl, rfl⟩
                have h4 : ¬ (i = c ∧ j = a ∧ c = d' ∧ c < a) := by
                  rintro ⟨rfl, rfl, rfl, _⟩; exact h2 ⟨rfl, rfl, rfl⟩
                simp [h1', h2', h3, h4]
          · simp only [hij, ite_false, Matrix.zero_apply]
            have h3 : ¬ (i = c ∧ j = d' ∧ a = c ∧ c < d') := by
              rintro ⟨rfl, rfl, _, hlt⟩; exact hij hlt
            have h4 : ¬ (i = c ∧ j = a ∧ c = d' ∧ c < a) := by
              rintro ⟨rfl, rfl, _, hlt⟩; exact hij hlt
            simp [h3, h4]
        simp_rw [hterm, Finset.sum_sub_distrib]
        have s1 : (∑ i : Fin m, ∑ j : Fin m, if i = c ∧ j = d' ∧ a = c ∧ c < d' then (z : ℂ) else 0) =
            if a = c ∧ c < d' then (z : ℂ) else 0 := by
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single d']
            · simp
            · intro j _ hj; simp [hj]
            · intro hd'; exact absurd (Finset.mem_univ _) hd'
          · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        have s2 : (∑ i : Fin m, ∑ j : Fin m, if i = c ∧ j = a ∧ c = d' ∧ c < a then (z : ℂ) else 0) =
            if c = d' ∧ c < a then (z : ℂ) else 0 := by
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro j _ hj; simp [hj]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [s1, s2]
      rw [hDc]
    · -- (core b', spec): by Hermiticity of `H_wit m z`
      have hH_sym : H_wit m z (a, core m b') (c, spec m) =
          star (H_wit m z (c, spec m) (a, core m b')) := ((H_wit_isHermitian m z).apply _ _).symm
      rw [hH_sym, H_wit_spec_core]
      have hne : (a, core m b') ≠ (c, spec m) := fun h => hcs b' (congrArg Prod.snd h)
      simp only [hne, ite_false, zero_add]
      have hDc : (∑ i : Fin m, ∑ j : Fin m, (if i < j then
            z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
          else 0) (a, core m b') (c, spec m)) =
          star ((if c = a ∧ a < b' then (z : ℂ) else 0) - (if a = b' ∧ a < c then (z : ℂ) else 0)) := by
        have hterm (i j : Fin m) :
            (if i < j then
              z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
            else 0) (a, core m b') (c, spec m) =
            (if i = a ∧ j = b' ∧ c = a ∧ a < b' then (z : ℂ) else 0) -
            (if i = a ∧ j = c ∧ a = b' ∧ a < c then (z : ℂ) else 0) := by
          by_cases hij : i < j
          · simp only [hij, ite_true, Matrix.sub_apply, Matrix.smul_apply, hE_cross,
              Complex.real_smul, Prod.mk.injEq, hsc, hcs, (core_injective m).eq_iff,
              and_false, and_true, ite_false, zero_add]
            have hneij : i ≠ j := ne_of_lt hij
            by_cases h1 : (a = i ∧ b' = j) ∧ c = i
            · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
              simp [hij, hneij]
            · by_cases h2 : (a = i ∧ b' = i) ∧ c = j
              · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
                simp [hij, hneij, hneij.symm]
              · have h3 : ¬ (i = a ∧ j = b' ∧ c = a ∧ a < b') := by
                  rintro ⟨rfl, rfl, rfl, _⟩; exact h1 ⟨⟨rfl, rfl⟩, rfl⟩
                have h4 : ¬ (i = a ∧ j = c ∧ a = b' ∧ a < c) := by
                  rintro ⟨rfl, rfl, rfl, _⟩; exact h2 ⟨⟨rfl, rfl⟩, rfl⟩
                simp [h1, h2, h3, h4]
          · simp only [hij, ite_false, Matrix.zero_apply]
            have h3 : ¬ (i = a ∧ j = b' ∧ c = a ∧ a < b') := by
              rintro ⟨rfl, rfl, _, hlt⟩; exact hij hlt
            have h4 : ¬ (i = a ∧ j = c ∧ a = b' ∧ a < c) := by
              rintro ⟨rfl, rfl, _, hlt⟩; exact hij hlt
            simp [h3, h4]
        simp_rw [hterm, Finset.sum_sub_distrib]
        have s1 : (∑ i : Fin m, ∑ j : Fin m, if i = a ∧ j = b' ∧ c = a ∧ a < b' then (z : ℂ) else 0) =
            if c = a ∧ a < b' then (z : ℂ) else 0 := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b']
            · simp
            · intro j _ hj; simp [hj]
            · intro hb'; exact absurd (Finset.mem_univ _) hb'
          · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have s2 : (∑ i : Fin m, ∑ j : Fin m, if i = a ∧ j = c ∧ a = b' ∧ a < c then (z : ℂ) else 0) =
            if a = b' ∧ a < c then (z : ℂ) else 0 := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro j _ hj; simp [hj]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        rw [s1, s2]
        have hst (p q : Prop) [Decidable p] [Decidable q] :
            star ((if p then (z : ℂ) else 0) - (if q then (z : ℂ) else 0)) =
              (if p then (z : ℂ) else 0) - (if q then (z : ℂ) else 0) := by
          by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
        rw [hst]
      rw [hDc]
    · -- (core b', core d')
      rw [H_wit_core_core]
      have hDc : (∑ i : Fin m, ∑ j : Fin m, (if i < j then
            z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
          else 0) (a, core m b') (c, core m d')) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        by_cases hij : i < j
        · simp [hij, hE_cross, hcs]
        · simp [hij]
      rw [hDc, add_zero]
      simp [hcs, (core_injective m).eq_iff]
  -- Now bound each piece:
  -- 1. `0 ≤ H₀ ≤ 1`
  have hH₀_psd : H₀.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun p => by
    split_ifs <;> norm_num
  have hH₀_ub : (1 - H₀).PosSemidef := by
    have e : (1 : M (Fin m × Fin (m + 1))) - H₀ =
        diagonal fun p => if p.2 = spec m then (1 : ℂ) else 0 := by
      ext p q; simp [H₀, diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [e]; exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> norm_num
  -- 2. `0 ≤ Dspec ≤ (m^2 * z^2) • 1`
  have hDspec_psd : Dspec.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun p => by
    split_ifs
    · have : (0 : ℝ) ≤ ((m - 1 - p.1.val : ℕ) : ℝ) * z ^ 2 := by positivity
      exact_mod_cast this
    · norm_num
  have hDspec_ub : (((m : ℝ) ^ 2 * z ^ 2) • (1 : M (Fin m × Fin (m + 1))) - Dspec).PosSemidef := by
    have e : ((m : ℝ) ^ 2 * z ^ 2) • (1 : M (Fin m × Fin (m + 1))) - Dspec =
        diagonal fun p =>
          (((m : ℝ) ^ 2 * z ^ 2 - (if p.2 = spec m then ((m - 1 - p.1.val : ℕ) : ℝ) * z ^ 2 else 0) : ℝ) : ℂ) := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Dspec, diagonal_apply,
        Complex.real_smul]
      by_cases hpq : p = q
      · subst hpq; by_cases hp : p.2 = spec m <;> simp [hp]
      · simp [hpq]
    rw [e]
    refine Matrix.posSemidef_diagonal_iff.mpr fun p => ?_
    rw [Complex.nonneg_iff]; refine ⟨?_, rfl⟩
    rw [Complex.ofReal_re]
    split_ifs
    · have hle : ((m - 1 - p.1.val : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        have h1 : m - 1 - p.1.val ≤ m := by omega
        have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (m : ℕ) ≤ m * m := Nat.le_mul_self m
          simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
        exact le_trans (by exact_mod_cast h1) h2
      nlinarith [sq_nonneg z]
    · rw [sub_zero]; positivity
  -- 3. `-(4 m^2 z) • 1 ≤ Dcross ≤ (4 m^2 z) • 1`
  have hcross_bound (p q : Fin m × Fin (m + 1)) :
      (2 • (1 : M (Fin m × Fin (m + 1))) + crossP p q).PosSemidef ∧
      (2 • (1 : M (Fin m × Fin (m + 1))) - crossP p q).PosSemidef := by
    have hE_le (r : Fin m × Fin (m + 1)) : ((1 : M (Fin m × Fin (m + 1))) - E r).PosSemidef := by
      have e : (1 : M (Fin m × Fin (m + 1))) - E r =
          diagonal fun x => if x = r then (0 : ℂ) else 1 := by
        ext x y; simp only [Matrix.sub_apply, Matrix.one_apply, E, out, vecMulVec_apply,
          Pi.star_apply, Pi.single_apply, diagonal_apply]
        by_cases hx : x = r <;> by_cases hy : y = r <;> by_cases hxy : x = y <;>
          simp_all
      rw [e]; exact Matrix.PosSemidef.diagonal fun x => by split_ifs <;> norm_num
    have hplus : E p + E q + crossP p q = out (Pi.single p 1 + Pi.single q 1) := by
      ext r s; simp [E, out, crossP, vecMulVec_apply]; ring
    have hminus : E p + E q - crossP p q = out (Pi.single p 1 - Pi.single q 1) := by
      ext r s; simp [E, out, crossP, vecMulVec_apply]; ring
    constructor
    · have e : (2 : ℝ) • (1 : M (Fin m × Fin (m + 1))) + crossP p q =
          ((1 - E p) + (1 - E q)) + (E p + E q + crossP p q) := by
        rw [two_smul]; abel
      rw [show (2 : ℕ) • (1 : M (Fin m × Fin (m + 1))) + crossP p q =
          (2 : ℝ) • (1 : M (Fin m × Fin (m + 1))) + crossP p q by simp [two_smul]]
      rw [e, hplus]
      exact ((hE_le p).add (hE_le q)).add (out_psd _)
    · have e : (2 : ℝ) • (1 : M (Fin m × Fin (m + 1))) - crossP p q =
          ((1 - E p) + (1 - E q)) + (E p + E q - crossP p q) := by
        rw [two_smul]; abel
      rw [show (2 : ℕ) • (1 : M (Fin m × Fin (m + 1))) - crossP p q =
          (2 : ℝ) • (1 : M (Fin m × Fin (m + 1))) - crossP p q by simp [two_smul]]
      rw [e, hminus]
      exact ((hE_le p).add (hE_le q)).add (out_psd _)
  have hsum_4m2 : (∑ _i : Fin m, ∑ _j : Fin m, (4 * z) • (1 : M (Fin m × Fin (m + 1)))) =
      (4 * (m : ℝ) ^ 2 * z) • (1 : M (Fin m × Fin (m + 1))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    congr 1; ring
  have hDcross_lo : ((4 * (m : ℝ) ^ 2 * z) • (1 : M (Fin m × Fin (m + 1))) + Dcross).PosSemidef := by
    rw [← hsum_4m2]
    have e : (∑ _i : Fin m, ∑ _j : Fin m, (4 * z) • (1 : M (Fin m × Fin (m + 1)))) + Dcross =
        ∑ i : Fin m, ∑ j : Fin m,
          ((4 * z) • (1 : M (Fin m × Fin (m + 1))) +
            if i < j then z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
            else 0) := by
      unfold Dcross; simp only [Finset.sum_add_distrib]
    rw [e]
    refine Matrix.posSemidef_sum Finset.univ fun i _ =>
      Matrix.posSemidef_sum Finset.univ fun j _ => ?_
    split_ifs
    · have he : (4 * z) • (1 : M (Fin m × Fin (m + 1))) +
          (z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)) =
          z • (2 • (1 : M (Fin m × Fin (m + 1))) + crossP (i, spec m) (i, core m j)) +
          z • (2 • (1 : M (Fin m × Fin (m + 1))) - crossP (j, spec m) (i, core m i)) := by
        simp only [smul_add, smul_sub, two_smul]
        have h4 : (4 * z) • (1 : M (Fin m × Fin (m + 1))) =
            (z • (1 : M (Fin m × Fin (m + 1))) + z • 1) + (z • 1 + z • 1) := by
          simp only [← add_smul]; congr 1; ring
        rw [h4]; abel
      rw [he]
      exact ((hcross_bound _ _).1.smul hz).add ((hcross_bound _ _).2.smul hz)
    · rw [add_zero]; exact Matrix.PosSemidef.one.smul (by positivity)
  have hDcross_hi : ((4 * (m : ℝ) ^ 2 * z) • (1 : M (Fin m × Fin (m + 1))) - Dcross).PosSemidef := by
    rw [← hsum_4m2]
    have e : (∑ _i : Fin m, ∑ _j : Fin m, (4 * z) • (1 : M (Fin m × Fin (m + 1)))) - Dcross =
        ∑ i : Fin m, ∑ j : Fin m,
          ((4 * z) • (1 : M (Fin m × Fin (m + 1))) -
            if i < j then z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)
            else 0) := by
      unfold Dcross; simp only [Finset.sum_sub_distrib]
    rw [e]
    refine Matrix.posSemidef_sum Finset.univ fun i _ =>
      Matrix.posSemidef_sum Finset.univ fun j _ => ?_
    split_ifs
    · have he : (4 * z) • (1 : M (Fin m × Fin (m + 1))) -
          (z • crossP (i, spec m) (i, core m j) - z • crossP (j, spec m) (i, core m i)) =
          z • (2 • (1 : M (Fin m × Fin (m + 1))) - crossP (i, spec m) (i, core m j)) +
          z • (2 • (1 : M (Fin m × Fin (m + 1))) + crossP (j, spec m) (i, core m i)) := by
        simp only [smul_add, smul_sub, two_smul]
        have h4 : (4 * z) • (1 : M (Fin m × Fin (m + 1))) =
            (z • (1 : M (Fin m × Fin (m + 1))) + z • 1) + (z • 1 + z • 1) := by
          simp only [← add_smul]; congr 1; ring
        rw [h4]; abel
      rw [he]
      exact ((hcross_bound _ _).2.smul hz).add ((hcross_bound _ _).1.smul hz)
    · rw [sub_zero]; exact Matrix.PosSemidef.one.smul (by positivity)
  -- Combine!
  constructor
  · rw [hH_decomp]
    have e : (4 * (m : ℝ) ^ 2 * z) • (1 : M (Fin m × Fin (m + 1))) + (H₀ + Dspec + Dcross) =
        H₀ + Dspec + ((4 * (m : ℝ) ^ 2 * z) • 1 + Dcross) := by abel
    rw [e]; exact (hH₀_psd.add hDspec_psd).add hDcross_lo
  · rw [hH_decomp]
    have e : (1 + 8 * (m : ℝ) ^ 2 * z + (m : ℝ) ^ 2 * z ^ 2 - 4 * (m : ℝ) ^ 2 * z) •
          (1 : M (Fin m × Fin (m + 1))) - (H₀ + Dspec + Dcross) =
        (1 - H₀) + (((m : ℝ) ^ 2 * z ^ 2) • 1 - Dspec) + ((4 * (m : ℝ) ^ 2 * z) • 1 - Dcross) := by
      have hs : (1 + 8 * (m : ℝ) ^ 2 * z + (m : ℝ) ^ 2 * z ^ 2 - 4 * (m : ℝ) ^ 2 * z) •
            (1 : M (Fin m × Fin (m + 1))) =
          1 + ((m : ℝ) ^ 2 * z ^ 2) • 1 + (4 * (m : ℝ) ^ 2 * z) • 1 := by
        calc (1 + 8 * (m : ℝ) ^ 2 * z + (m : ℝ) ^ 2 * z ^ 2 - 4 * (m : ℝ) ^ 2 * z) •
              (1 : M (Fin m × Fin (m + 1)))
            = ((1 : ℝ) + (m : ℝ) ^ 2 * z ^ 2 + 4 * (m : ℝ) ^ 2 * z) • (1 : M (Fin m × Fin (m + 1))) := by
              congr 1; ring
          _ = (1 : ℝ) • 1 + ((m : ℝ) ^ 2 * z ^ 2) • 1 + (4 * (m : ℝ) ^ 2 * z) • 1 := by
              rw [add_smul, add_smul]
          _ = 1 + ((m : ℝ) ^ 2 * z ^ 2) • 1 + (4 * (m : ℝ) ^ 2 * z) • 1 := by
              rw [one_smul]
      rw [hs]; abel
    rw [e]; exact (hH₀_ub.add hDspec_ub).add hDcross_hi

end WitnessFamily

/-- Isometric zero-padding preserves `state`, `neg`, and dual witness bounds whenever `0 ∈ [-l, w-l]`. -/
lemma padIso_state (f : I ↪ K) (g : J ↪ L) {R : M (I × J)} (hr : state R) :
    state (padIso (f.prodMap g) R) := by
  refine ⟨?_, ?_⟩
  · exact hr.1.mul_mul_conjTranspose_same (embedIso (f.prodMap g))
  · unfold padIso
    rw [Matrix.trace_mul_cycle, embedIso_isometry, Matrix.one_mul, hr.2]

lemma padIso_traceNorm (f : I ↪ K) (g : J ↪ L) {X : M (I × J)} (hx : X.IsHermitian) :
    tn (padIso (f.prodMap g) X) = tn X := by
  let fg := f.prodMap g
  have hX_pad : (padIso fg X).IsHermitian := by
    unfold padIso
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hx.eq, Matrix.mul_assoc]
  let B := CFC.sqrt (Xᴴ * X)
  have hB_psd : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_sq : B * B = X * X := by
    calc B * B = Xᴴ * X := CFC.sqrt_mul_sqrt_self (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).nonneg
      _ = X * X := by rw [hx.eq]
  have hBp_sq : padIso fg B * padIso fg B = padIso fg X * padIso fg X := by
    rw [padIso_mul, padIso_mul, hB_sq]
  have hBp_psd : (padIso fg B).PosSemidef := hB_psd.mul_mul_conjTranspose_same (embedIso fg)
  have hBp_abs : CFC.sqrt ((padIso fg X)ᴴ * padIso fg X) = padIso fg B := by
    rw [← cfc_abs_eq_sqrt_conjTranspose_mul hX_pad]
    exact cfc_abs_eq_of_posSemidef_sq hX_pad hBp_psd hBp_sq
  unfold tn traceNorm
  rw [hBp_abs]
  unfold padIso
  rw [Matrix.trace_mul_cycle, embedIso_isometry, Matrix.one_mul]

lemma padIso_neg (f : I ↪ K) (g : J ↪ L) {R : M (I × J)} (hr : state R) :
    neg (padIso (f.prodMap g) R) = neg R := by
  unfold neg pt
  rw [partialTranspose_padIso, padIso_traceNorm f g (partialTranspose_isHermitian hr.1.isHermitian)]

lemma padIso_one_sub_psd (f : I ↪ K) (g : J ↪ L) :
    ((1 : M (K × L)) - padIso (f.prodMap g) 1).PosSemidef := by
  let fg := f.prodMap g
  have e : (1 : M (K × L)) - padIso fg 1 =
      diagonal fun x => if x ∈ Set.range fg then (0 : ℂ) else 1 := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, padIso, Matrix.mul_one, Matrix.mul_apply,
      embedIso, Matrix.conjTranspose_apply, Matrix.of_apply, diagonal_apply]
    have hsum : (∑ k : I × J, (if fg k = x then (1 : ℂ) else 0) *
          star (if fg k = y then (1 : ℂ) else 0)) =
        if x = y ∧ x ∈ Set.range fg then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy
        by_cases hr : x ∈ Set.range fg
        · obtain ⟨k, rfl⟩ := hr
          rw [show (if fg k = fg k ∧ fg k ∈ Set.range fg then (1 : ℂ) else 0) = 1 by simp,
            Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [fg.injective.eq_iff, hj]
          · intro hk; exact absurd (Finset.mem_univ _) hk
        · rw [show (if x = x ∧ x ∈ Set.range fg then (1 : ℂ) else 0) = 0 by simp [hr],
            Finset.sum_eq_zero]
          intro j _
          have hne : fg j ≠ x := fun h => hr ⟨j, h⟩
          simp [hne]
      · rw [show (if x = y ∧ x ∈ Set.range fg then (1 : ℂ) else 0) = 0 by simp [hxy],
          Finset.sum_eq_zero]
        intro j _
        by_cases hj : fg j = x
        · simp only [hj, hxy, ite_true, ite_false, star_zero, mul_zero]
        · simp [hj]
    rw [hsum]
    by_cases hxy : x = y <;> by_cases hr : x ∈ Set.range fg
    · subst hxy; simp only [hr, and_self, ite_true, sub_self]
    · subst hxy; simp only [hr, and_false, ite_true, ite_false, sub_zero]
    · simp only [hxy, false_and, ite_false, sub_zero]
    · simp only [hxy, false_and, ite_false, sub_zero]
  rw [e]
  exact Matrix.posSemidef_diagonal_iff.mpr fun x => by split_ifs <;> norm_num

/-- Sharp lower bound lifted to ANY `Fin m' × Fin n'` with `2 ≤ m ≤ m'` and `m + 1 ≤ n'`:
for every `c < m`, there exists an NPT state `R` with `c * neg R < opt R`. -/
theorem sharp_lower_of_le_succ {m m' n' : ℕ} (hm : 2 ≤ m) (hmm : m ≤ m') (hmn : m + 1 ≤ n')
    {c : ℝ} (hc : c < (m : ℝ)) :
    ∃ R : M (Fin m' × Fin n'), state R ∧ 0 < neg R ∧ c * neg R < opt R := by
  let c₀ : ℝ := max c 0
  have hc₀_nn : 0 ≤ c₀ := le_max_right c 0
  have hc₀_lt : c₀ < (m : ℝ) := max_lt hc (by exact_mod_cast (by omega : 0 < m))
  let t : ℝ := (c₀ + (m : ℝ)) / 2
  have ht_nn : 0 ≤ t := by dsimp [t]; linarith
  have ht_lt : t < (m : ℝ) := by dsimp [t]; linarith
  have hc₀_lt_t : c₀ < t := by dsimp [t]; linarith
  -- Choose `z > 0` small enough that `c₀ * (1 + 8 m^2 z + m^2 z^2) ≤ t`!
  let M2 : ℝ := (m : ℝ) ^ 2
  have hM2_pos : 0 < M2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  let z : ℝ := min 1 ((t - c₀) / (9 * M2 * (c₀ + 1)))
  have hz_pos : 0 < z := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hz_le1 : z ≤ 1 := min_le_left _ _
  have hz_le2 : z ≤ (t - c₀) / (9 * M2 * (c₀ + 1)) := min_le_right _ _
  let l : ℝ := 4 * M2 * z
  let w : ℝ := 1 + 8 * M2 * z + M2 * z ^ 2
  have hw_pos : 0 < w := by positivity
  have hl_nn : 0 ≤ l := by positivity
  have hwl_nn : 0 ≤ w - l := by
    have : w - l = 1 + 4 * M2 * z + M2 * z ^ 2 := by unfold w l; ring
    rw [this]; positivity
  have hc₀w_le_t : c₀ * w ≤ t := by
    have hz2_le : z ^ 2 ≤ z := by nlinarith
    have hw_le : w ≤ 1 + 9 * M2 * z := by unfold w; nlinarith
    have h9 : 9 * M2 * z * (c₀ + 1) ≤ t - c₀ := by
      have hden : 0 < 9 * M2 * (c₀ + 1) := by positivity
      have hmul := (le_div_iff₀ hden).mp hz_le2
      linarith
    have hmul2 : c₀ * (9 * M2 * z) ≤ 9 * M2 * z * (c₀ + 1) := by nlinarith
    nlinarith
  -- Extract primal state `R₀` on `Fin m × Fin (m + 1)` via Hahn–Banach separation!
  have hnot := H_wit_not_mem_decomposableCone m hm hz_pos ht_lt
  obtain ⟨R₀, hR₀_psd, hR₀_tr, hsep⟩ :=
    exists_state_of_not_mem_decomposableCone (H_wit_isHermitian m z) ht_nn hnot
  have hR₀_state : state R₀ := ⟨hR₀_psd, hR₀_tr⟩
  -- Embed `R₀` and `H_wit m z` into `Fin m' × Fin n'` via `padIso`!
  let f : Fin m ↪ Fin m' := Fin.castLEEmb hmm
  let g : Fin (m + 1) ↪ Fin n' := Fin.castLEEmb hmn
  let fg := f.prodMap g
  let R : M (Fin m' × Fin n') := padIso fg R₀
  have hR_state : state R := padIso_state f g hR₀_state
  have hR_neg : neg R = neg R₀ := padIso_neg f g hR₀_state
  -- Pad the dual witness `A_wit`, `B_wit`, `H_wit`
  let A' : M (Fin m' × Fin n') := padIso fg (A_wit m z)
  let B' : M (Fin m' × Fin n') := padIso fg (B_wit m)
  let H' : M (Fin m' × Fin n') := padIso fg (H_wit m z)
  have hA'_psd : A'.PosSemidef := (A_wit_psd m z).mul_mul_conjTranspose_same (embedIso fg)
  have hB'_psd : B'.PosSemidef := (B_wit_psd m).mul_mul_conjTranspose_same (embedIso fg)
  have hH'_eq : H' = partialTranspose A' + B' := by
    unfold H' A' B' H_wit
    rw [show fg = f.prodMap g from rfl, partialTranspose_padIso f g (A_wit m z)]
    unfold padIso; rw [Matrix.mul_add, Matrix.add_mul]
  obtain ⟨hH_lo, hH_hi⟩ := H_wit_width_bounds m hz_pos.le
  have hH'_lo : (l • (1 : M (Fin m' × Fin n')) + H').PosSemidef := by
    have e : l • (1 : M (Fin m' × Fin n')) + H' =
        l • ((1 : M (Fin m' × Fin n')) - padIso fg 1) +
          padIso fg (l • (1 : M (Fin m × Fin (m + 1))) + H_wit m z) := by
      unfold H' padIso
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e]
    exact ((padIso_one_sub_psd f g).smul hl_nn).add
      (hH_lo.mul_mul_conjTranspose_same (embedIso fg))
  have hH'_hi : ((w - l) • (1 : M (Fin m' × Fin n')) - H').PosSemidef := by
    have e : (w - l) • (1 : M (Fin m' × Fin n')) - H' =
        (w - l) • ((1 : M (Fin m' × Fin n')) - padIso fg 1) +
          padIso fg ((w - l) • (1 : M (Fin m × Fin (m + 1))) - H_wit m z) := by
      unfold H' padIso
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e]
    exact ((padIso_one_sub_psd f g).smul hwl_nn).add
      (hH_hi.mul_mul_conjTranspose_same (embedIso fg))
  have htr_eq : (H' * partialTranspose R).trace = (H_wit m z * partialTranspose R₀).trace := by
    unfold H' R
    rw [show fg = f.prodMap g from rfl, partialTranspose_padIso, padIso_mul]
    unfold padIso
    rw [Matrix.trace_mul_cycle, embedIso_isometry, Matrix.one_mul]
  have hlow := lower_opt hR_state hA'_psd hB'_psd hH'_eq hw_pos hH'_lo hH'_hi
  rw [htr_eq] at hlow
  have hsep' : t * neg R < w * opt R := by
    rw [hR_neg]
    exact lt_of_lt_of_le hsep hlow
  -- Prove `0 < neg R`!
  have hneg_nn : 0 ≤ neg R := neg_nonneg hR_state
  have hneg_pos : 0 < neg R := by
    by_contra h0
    have hneg0 : neg R = 0 := le_antisymm (not_lt.mp h0) hneg_nn
    have hopt_le : opt R ≤ min (Fintype.card (Fin m') : ℝ) (Fintype.card (Fin n') : ℝ) * neg R :=
      universalUpper hR_state
    rw [hneg0, mul_zero] at hopt_le hsep'
    nlinarith
  have hc_le_c₀ : c ≤ c₀ := le_max_left c 0
  have hstrict : c * neg R < opt R := by
    have h1 : c * neg R * w ≤ c₀ * w * neg R := by
      have : c * neg R * w = (c * w) * neg R := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c₀ hw_pos.le) hneg_nn
    have h2 : c₀ * w * neg R ≤ t * neg R := mul_le_mul_of_nonneg_right hc₀w_le_t hneg_nn
    have h3 : c * neg R * w < opt R * w := by linarith
    exact lt_of_mul_lt_mul_right h3 hw_pos.le
  exact ⟨R, hR_state, hneg_pos, hstrict⟩

/-- **Flagship Main Theorem (Exact Sharp Constant for All Non-Square Dimensions `m ≠ n`):**
For every `m, n ≥ 2` with `m ≠ n`:
`sharpConstant m n = min m n`, and the supremum is strictly unattained on every state. -/
theorem exact_sharp_constant_rect {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : m ≠ n) :
    sharpConstant m n = min (m : ℝ) (n : ℝ) ∧
    (∀ R : M (Fin m × Fin n), state R → 0 < neg R → opt R / neg R < min (m : ℝ) (n : ℝ)) := by
  let S : Set ℝ := {r : ℝ | ∃ R : M (Fin m × Fin n), state R ∧ 0 < neg R ∧ r = opt R / neg R}
  have hstrict : ∀ R : M (Fin m × Fin n), state R → 0 < neg R →
      opt R / neg R < min (m : ℝ) (n : ℝ) := by
    intro R hR hpos
    rw [div_lt_iff₀ hpos]
    simpa [Fintype.card_fin] using universalUpper_strict hR (by simpa using hm) (by simpa using hn) hpos
  have hub : ∀ r ∈ S, r ≤ min (m : ℝ) (n : ℝ) := by
    rintro _ ⟨R, hR, hpos, rfl⟩
    exact (hstrict R hR hpos).le
  have hlb : ∀ c : ℝ, c < min (m : ℝ) (n : ℝ) → ∃ r ∈ S, c < r := by
    intro c hc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc' : c < (m : ℝ) := lt_of_lt_of_le hc (min_le_left _ _)
      obtain ⟨R, hR, hpos, hgtR⟩ := sharp_lower_of_le_succ hm le_rfl (by omega : m + 1 ≤ n) hc'
      exact ⟨opt R / neg R, ⟨R, hR, hpos, rfl⟩, (lt_div_iff₀ hpos).mpr hgtR⟩
    · have hc' : c < (n : ℝ) := lt_of_lt_of_le hc (min_le_right _ _)
      obtain ⟨R₀, hR₀, hpos₀, hgtR₀⟩ := sharp_lower_of_le_succ hn le_rfl (by omega : n + 1 ≤ m) hc'
      let R : M (Fin m × Fin n) := swapMat R₀
      have hR : state R := (swap_state_iff R₀).mpr hR₀
      have hneg : neg R = neg R₀ := neg_swap hR₀.1.isHermitian
      have hopt : opt R = opt R₀ := opt_swap hR₀.1.isHermitian
      have hpos : 0 < neg R := by rwa [hneg]
      have hgtR : c * neg R < opt R := by rwa [hneg, hopt]
      exact ⟨opt R / neg R, ⟨R, hR, hpos, rfl⟩, (lt_div_iff₀ hpos).mpr hgtR⟩
  have hne_S : S.Nonempty := by
    have h0 : (0 : ℝ) < min (m : ℝ) (n : ℝ) :=
      lt_min (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast (by omega : 0 < n))
    obtain ⟨r, hr, _⟩ := hlb 0 h0
    exact ⟨r, hr⟩
  have hbdd : BddAbove S := ⟨min (m : ℝ) (n : ℝ), hub⟩
  refine ⟨le_antisymm (csSup_le hne_S hub) ?_, hstrict⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr, hcr⟩ := hlb (sSup S) hlt
  exact not_lt_of_ge (le_csSup hbdd hr) hcr

/-- **Square-Dimension Theorem:** For every `m ≥ 2`, `m - 1 ≤ sharpConstant m m ≤ m`, and
`opt R / neg R < m` strictly on every NPT state. -/
theorem square_constant_bounds {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) - 1 ≤ sharpConstant m m ∧ sharpConstant m m ≤ (m : ℝ) ∧
    (∀ R : M (Fin m × Fin m), state R → 0 < neg R → opt R / neg R < (m : ℝ)) := by
  let S : Set ℝ := {r : ℝ | ∃ R : M (Fin m × Fin m), state R ∧ 0 < neg R ∧ r = opt R / neg R}
  have hstrict : ∀ R : M (Fin m × Fin m), state R → 0 < neg R → opt R / neg R < (m : ℝ) := by
    intro R hR hpos
    rw [div_lt_iff₀ hpos]
    simpa [Fintype.card_fin] using universalUpper_strict hR (by simpa using hm) (by simpa using hm) hpos
  have hub : ∀ r ∈ S, r ≤ (m : ℝ) := by
    rintro _ ⟨R, hR, hpos, rfl⟩
    exact (hstrict R hR hpos).le
  have hbdd : BddAbove S := ⟨(m : ℝ), hub⟩
  -- Exhibit an NPT state on `Fin m × Fin m` (embedded Bell state `(|00⟩ + |11⟩)/√2`) for `m = 2`,
  -- and use `sharp_lower_of_le_succ` from `(m - 1) × m` for `m ≥ 3`!
  by_cases hm3 : 3 ≤ m
  · have hlb : ∀ c : ℝ, c < (m : ℝ) - 1 → ∃ r ∈ S, c < r := by
      intro c hc
      have hc' : c < ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; exact hc
      obtain ⟨R, hR, hpos, hgt⟩ :=
        sharp_lower_of_le_succ (m := m - 1) (m' := m) (n' := m) (by omega) (by omega) (by omega) hc'
      exact ⟨opt R / neg R, ⟨R, hR, hpos, rfl⟩, (lt_div_iff₀ hpos).mpr hgt⟩
    have hne_S : S.Nonempty := by
      have hm3r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      obtain ⟨r, hr, _⟩ := hlb 0 (by linarith)
      exact ⟨r, hr⟩
    refine ⟨?_, csSup_le hne_S hub, hstrict⟩
    by_contra hlt; push Not at hlt
    obtain ⟨r, hr, hcr⟩ := hlb (sSup S) hlt
    exact not_lt_of_ge (le_csSup hbdd hr) hcr
  · have hm2 : m = 2 := by omega
    subst hm2
    let b : Fin 2 × Fin 2 → ℂ :=
      fun p => if p = (0, 0) ∨ p = (1, 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
    let R : M (Fin 2 × Fin 2) := out b
    have hR_psd : R.PosSemidef := out_psd b
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hR_tr : R.trace = 1 := by
      simp only [R, out, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, b,
        Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]
      norm_num [hsq]
    have hR_state : state R := ⟨hR_psd, hR_tr⟩
    let a : Fin 2 × Fin 2 → ℂ := fun p =>
      (if p = (0, 1) then (1 : ℂ) else 0) - (if p = (1, 0) then 1 else 0)
    let F : M (Fin 2 × Fin 2) := 1 - out a
    have hFp : (1 + F).PosSemidef := by
      have e : (1 : M (Fin 2 × Fin 2)) + F =
          diagonal (fun p => if p = (0, 0) ∨ p = (1, 1) then (2 : ℂ) else 0) +
          out (fun p => (if p = (0, 1) then (1 : ℂ) else 0) + (if p = (1, 0) then 1 else 0)) := by
        ext ⟨i, j⟩ ⟨k, l⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          norm_num [F, out, a, vecMulVec_apply, diagonal_apply, Matrix.one_apply]
      rw [e]
      exact (Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> norm_num).add (out_psd _)
    have hFm : (1 - F).PosSemidef := by
      have e : (1 : M (Fin 2 × Fin 2)) - F = out a := by unfold F; abel
      rw [e]; exact out_psd a
    have hdual := traceNorm_dual_le (partialTranspose_isHermitian hR_psd.isHermitian) hFp hFm
    have hFR : (F * pt R).trace.re = 2 := by
      have he : (F * pt R).trace = 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, F, pt, partialTranspose,
          R, out, a, b, vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]
        norm_num [hsq]
      rw [he]; simp
    have hpos : 0 < neg R := by unfold neg; linarith
    have hge1 : (1 : ℝ) ≤ opt R / neg R := (le_div_iff₀ hpos).mpr (by simpa using opt_ge_neg hR_state)
    have hmem : opt R / neg R ∈ S := ⟨R, hR_state, hpos, rfl⟩
    refine ⟨?_, csSup_le ⟨_, hmem⟩ hub, hstrict⟩
    calc ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
      _ ≤ opt R / neg R := hge1
      _ ≤ sSup S := le_csSup hbdd hmem

end GanardiSharp
