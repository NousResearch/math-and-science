import NousLib.BipartitePartialTranspose
/-!
# Bipartite Block-Pinching PPT Domination & Decomposable Witness Separation

Dimension-parametric primitives for bipartite complex matrices `Matrix (I × J) (I × J) ℂ`:
- Pairwise-difference block-pinching PPT domination on subsystem `I` (`pinchLeft`) and
  subsystem `J` (`pinchRight`), attaining trace cost `min |I| |J| * Tr(Y)`.
  This lifts `NousLib.SignedTransposeSplit` from real symmetric matrices to complex
  Hermitian matrices with explicit PPT domination `Q ≥ Y, Q^{T₂} ≥ 0`.
- Trace-norm primal-dual bounds (`trace_mul_posSemidef_re_nonneg`, `partialTranspose_trace_mul`,
  `traceNorm_dual_le`, `traceNorm_le_of_posSemidef_repair`).
- Exact closedness of the bounded decomposable cone
  `C_t = {P^{T₂} + Q | P ≥ 0, 0 ≤ Q ≤ t • 1}` and finite-dimensional Hahn–Banach
  primal-state extraction (`exists_state_of_not_mem_decomposableCone`).
-/

open Matrix ComplexOrder NousLib.BipartitePartialTranspose
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section

namespace NousLib.BipartitePinchingRepair

variable {ι I J : Type}
  [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Trace norm `‖X‖₁ = Re Tr √(Xᴴ X)`. -/
def traceNorm (X : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

lemma traceNorm_nonneg (X : Matrix ι ι ℂ) : 0 ≤ traceNorm X := by
  unfold traceNorm
  exact (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg).1

lemma trace_mul_posSemidef_re_nonneg {A B : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let T := CFC.sqrt A
  have ht : T.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : T * T = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have h := (hb.mul_mul_conjTranspose_same T).trace_nonneg
  rw [ht.isHermitian.eq, trace_mul_cycle, hs] at h
  exact (Complex.nonneg_iff.mp h).1

lemma partialTranspose_trace_mul (A B : Matrix (I × J) (I × J) ℂ) :
    (partialTranspose A * partialTranspose B).trace = (A * B).trace := by
  have aux (P Q : Matrix (I × J) (I × J) ℂ) :
      (P * Q).trace = ∑ i, ∑ j, ∑ k, ∑ l, P (i, l) (k, j) * Q (k, j) (i, l) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
  rw [aux A B]
  have e (P Q : Matrix (I × J) (I × J) ℂ) :
      (P * Q).trace = ∑ i, ∑ j, ∑ k, ∑ l, P (i, j) (k, l) * Q (k, l) (i, j) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [e]; rfl

lemma partialTranspose_trace (A : Matrix (I × J) (I × J) ℂ) :
    (partialTranspose A).trace = A.trace := by
  simp [Matrix.trace, partialTranspose]

lemma traceNorm_dual_le {X F : Matrix ι ι ℂ} (hx : X.IsHermitian)
    (hp : (1 + F).PosSemidef) (hm : (1 - F).PosSemidef) :
    (F * X).trace.re ≤ traceNorm X := by
  let T := cfc (fun x : ℝ => |x|) X
  have a : X ≤ T := by
    have h := (cfc_le_iff (id : ℝ → ℝ) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2
      (fun x _ => le_abs_self x)
    rwa [cfc_id ℝ X hx.isSelfAdjoint] at h
  have b : -X ≤ T := by
    have h := (cfc_le_iff (fun x : ℝ => -id x) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2
      (fun x _ => neg_le_abs x)
    rwa [cfc_neg, cfc_id ℝ X hx.isSelfAdjoint] at h
  have p := trace_mul_posSemidef_re_nonneg hp (nonneg_iff_posSemidef.mp (sub_nonneg.mpr a))
  have m := trace_mul_posSemidef_re_nonneg hm (nonneg_iff_posSemidef.mp (sub_nonneg.mpr b))
  simp only [sub_neg_eq_add, add_mul, sub_mul, one_mul, mul_sub, mul_add, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re] at p m
  have eq : traceNorm X = T.trace.re := by
    unfold traceNorm T; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]
  rw [eq]; linarith

lemma traceNorm_le_of_posSemidef_repair {X Y : Matrix ι ι ℂ} (hx : X.IsHermitian)
    (hy : Y.PosSemidef) (hp : (X + Y).PosSemidef) :
    traceNorm X ≤ X.trace.re + 2 * Y.trace.re := by
  let f : ℝ → ℝ := fun t => if t < 0 then -1 else 1
  let F := cfc f X
  have hc := (Matrix.finite_real_spectrum (A := X)).continuousOn f
  have hp' : (1 + F).PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    unfold F
    rw [← cfc_one ℝ X hx.isSelfAdjoint, ← cfc_add X 1 f (hg := hc)]
    apply cfc_nonneg; intro t _; simp [f]; split <;> norm_num
  have hm' : (1 - F).PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    unfold F
    rw [← cfc_one ℝ X hx.isSelfAdjoint, ← cfc_sub 1 f X (hg := hc)]
    apply cfc_nonneg; intro t _; simp [f]; split <;> norm_num
  have he : traceNorm X = (F * X).trace.re := by
    have h : (fun t => f t * id t) = (fun t : ℝ => |t|) := by
      funext t; simp only [f, id]
      split <;> simp_all only [neg_one_mul, one_mul, abs_of_neg, abs_of_nonneg, not_lt]
    have k := cfc_mul f id X hc (by fun_prop)
    rw [h, cfc_id ℝ X hx.isSelfAdjoint, cfc_abs_eq_sqrt_conjTranspose_mul hx] at k
    unfold traceNorm F; rw [k]
  have u := trace_mul_posSemidef_re_nonneg hp' hy
  have v := trace_mul_posSemidef_re_nonneg hm' hp
  simp only [add_mul, sub_mul, one_mul, mul_add, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re] at u v
  linarith

/-! ### Pairwise-Difference Block-Pinching PPT Domination -/

/-- Local coordinate projector `|a⟩⟨a| ⊗ I_J` on subsystem `I`. -/
def projLeft (a : I) : Matrix (I × J) (I × J) ℂ :=
  diagonal (fun i : I × J => if i.1 = a then (1 : ℂ) else 0)

/-- Local coordinate projector `I_I ⊗ |b⟩⟨b|` on subsystem `J`. -/
def projRight (b : J) : Matrix (I × J) (I × J) ℂ :=
  diagonal (fun i : I × J => if i.2 = b then (1 : ℂ) else 0)

/-- Block-diagonal pinching on subsystem `I`. -/
def pinchLeftOp (Y : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  ∑ a : I, projLeft a * Y * (projLeft a)ᴴ

/-- Block-diagonal pinching on subsystem `J`. -/
def pinchRightOp (Y : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  ∑ b : J, projRight b * Y * (projRight b)ᴴ

lemma pinchLeftOp_apply (Y : Matrix (I × J) (I × J) ℂ) (i j : I × J) :
    pinchLeftOp Y i j = if i.1 = j.1 then Y i j else 0 := by
  unfold pinchLeftOp projLeft
  simp only [Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  have hterm (a : I) :
      (if i.1 = a then (1 : ℂ) else 0) * Y i j * star (if j.1 = a then (1 : ℂ) else 0) =
        if i.1 = a ∧ j.1 = a then Y i j else 0 := by
    by_cases hi : i.1 = a <;> by_cases hj : j.1 = a <;> simp [hi, hj]
  simp only [Pi.star_apply, hterm]
  by_cases h : i.1 = j.1
  · rw [show (if i.1 = j.1 then Y i j else 0) = Y i j by simp [h], Finset.sum_eq_single i.1]
    · simp [h]
    · intro a _ ha; simp [Ne.symm ha]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [show (if i.1 = j.1 then Y i j else 0) = 0 by simp [h], Finset.sum_eq_zero]
    intro a _
    by_cases ha : i.1 = a
    · subst ha; simp [Ne.symm h]
    · simp [ha]

lemma pinchRightOp_apply (Y : Matrix (I × J) (I × J) ℂ) (i j : I × J) :
    pinchRightOp Y i j = if i.2 = j.2 then Y i j else 0 := by
  unfold pinchRightOp projRight
  simp only [Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  have hterm (b : J) :
      (if i.2 = b then (1 : ℂ) else 0) * Y i j * star (if j.2 = b then (1 : ℂ) else 0) =
        if i.2 = b ∧ j.2 = b then Y i j else 0 := by
    by_cases hi : i.2 = b <;> by_cases hj : j.2 = b <;> simp [hi, hj]
  simp only [Pi.star_apply, hterm]
  by_cases h : i.2 = j.2
  · rw [show (if i.2 = j.2 then Y i j else 0) = Y i j by simp [h], Finset.sum_eq_single i.2]
    · simp [h]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · rw [show (if i.2 = j.2 then Y i j else 0) = 0 by simp [h], Finset.sum_eq_zero]
    intro b _
    by_cases hb : i.2 = b
    · subst hb; simp [Ne.symm h]
    · simp [hb]

/-- Pairwise-difference pinching domination on subsystem `I`:
`Q = |I| • pinchLeftOp Y` is PPT, satisfies `Q ≥ Y`, and has `Tr(Q) = |I| * Tr(Y)`. -/
theorem pinchLeft {Y : Matrix (I × J) (I × J) ℂ} (hy : Y.PosSemidef) :
    ∃ Q : Matrix (I × J) (I × J) ℂ,
      Q.PosSemidef ∧ (partialTranspose Q).PosSemidef ∧ (Q - Y).PosSemidef ∧
        Q.trace = (Fintype.card I : ℂ) * Y.trace := by
  let P := pinchLeftOp Y
  have hp : P.PosSemidef := Matrix.posSemidef_sum Finset.univ fun a _ =>
    hy.mul_mul_conjTranspose_same (projLeft a)
  have hpt : partialTranspose P = Pᵀ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [partialTranspose, transpose_apply, P, pinchLeftOp_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  let Q := (Fintype.card I : ℝ) • P
  refine ⟨Q, hp.smul (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · have hsm : partialTranspose ((Fintype.card I : ℝ) • P) =
        (Fintype.card I : ℝ) • partialTranspose P := by ext i j; rfl
    rw [hsm, hpt]
    exact hp.transpose.smul (Nat.cast_nonneg _)
  · have hdiff : Q - Y = (1 / 2 : ℝ) • ∑ a : I, ∑ b : I,
        (projLeft a - projLeft b) * Y * (projLeft a - projLeft b)ᴴ := by
      ext ⟨r, u⟩ ⟨s, v⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Q, P,
        pinchLeftOp_apply, Complex.real_smul]
      have hterm (a b : I) :
          ((projLeft a - projLeft b : Matrix (I × J) (I × J) ℂ) * Y *
            (projLeft a - projLeft b : Matrix (I × J) (I × J) ℂ)ᴴ) (r, u) (s, v) =
            ((if r = a then (1 : ℂ) else 0) - (if r = b then 1 else 0)) *
            ((if s = a then (1 : ℂ) else 0) - (if s = b then 1 else 0)) * Y (r, u) (s, v) := by
        have hdiag (c d : I) :
            (projLeft c - projLeft d : Matrix (I × J) (I × J) ℂ) = diagonal (fun x : I × J =>
              (if x.1 = c then (1 : ℂ) else 0) - (if x.1 = d then 1 else 0)) := by
          ext x y; simp [projLeft, diagonal_apply]; split_ifs <;> ring
        rw [hdiag a b, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Pi.star_apply]
        by_cases h1 : r = a <;> by_cases h2 : r = b <;> by_cases h3 : s = a <;>
          by_cases h4 : s = b <;> simp [h1, h2, h3, h4] <;> ring
      simp_rw [hterm]
      have hpull : (∑ a : I, ∑ b : I,
            ((if r = a then (1 : ℂ) else 0) - (if r = b then 1 else 0)) *
            ((if s = a then (1 : ℂ) else 0) - (if s = b then 1 else 0)) * Y (r, u) (s, v)) =
          (∑ a : I, ∑ b : I,
            ((if r = a then (1 : ℂ) else 0) - (if r = b then 1 else 0)) *
            ((if s = a then (1 : ℂ) else 0) - (if s = b then 1 else 0))) * Y (r, u) (s, v) := by
        simp_rw [← Finset.sum_mul]
      rw [hpull]
      have hsum : (∑ a : I, ∑ b : I,
            ((if r = a then (1 : ℂ) else 0) - (if r = b then 1 else 0)) *
            ((if s = a then (1 : ℂ) else 0) - (if s = b then 1 else 0))) =
            2 * ((if r = s then (Fintype.card I : ℂ) else 0) - 1) := by
        have exp (a b : I) :
            ((if r = a then (1 : ℂ) else 0) - (if r = b then 1 else 0)) *
            ((if s = a then (1 : ℂ) else 0) - (if s = b then 1 else 0)) =
            (if r = a ∧ s = a then 1 else 0) + (if r = b ∧ s = b then 1 else 0) -
            (if r = a ∧ s = b then 1 else 0) - (if r = b ∧ s = a then 1 else 0) := by
          split_ifs <;> simp_all
        simp_rw [exp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : (∑ a : I, ∑ _b : I, (if r = a ∧ s = a then (1 : ℂ) else 0)) =
            if r = s then (Fintype.card I : ℂ) else 0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          by_cases h : r = s
          · subst h; rw [show (if r = r then (Fintype.card I : ℂ) else 0) = (Fintype.card I : ℂ) by simp,
              Finset.sum_eq_single r]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · intro hr; exact absurd (Finset.mem_univ _) hr
          · rw [show (if r = s then (Fintype.card I : ℂ) else 0) = 0 by simp [h], Finset.sum_eq_zero]
            intro a _
            by_cases ha : r = a
            · subst ha; simp [Ne.symm h]
            · simp [ha]
        have s2 : (∑ _a : I, ∑ b : I, (if r = b ∧ s = b then (1 : ℂ) else 0)) =
            if r = s then (Fintype.card I : ℂ) else 0 := by
          rw [Finset.sum_comm]; exact s1
        have s3 : (∑ a : I, ∑ b : I, (if r = a ∧ s = b then (1 : ℂ) else 0)) = 1 := by
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single s] <;> simp (config := { contextual := true }) [eq_comm]
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        have s4 : (∑ a : I, ∑ b : I, (if r = b ∧ s = a then (1 : ℂ) else 0)) = 1 := by
          rw [Finset.sum_comm]; exact s3
        rw [s1, s2, s3, s4]; ring
      rw [hsum]
      by_cases h : r = s
      · simp [h]; ring
      · simp [h]
    rw [hdiff]
    refine (Matrix.posSemidef_sum Finset.univ fun a _ =>
      Matrix.posSemidef_sum Finset.univ fun b _ =>
        hy.mul_mul_conjTranspose_same (projLeft a - projLeft b)).smul (by norm_num)
  · simp [Q, P, trace, pinchLeftOp_apply, Complex.real_smul, Finset.mul_sum]

/-- Pairwise-difference pinching domination on subsystem `J`:
`Q = |J| • pinchRightOp Y` is fixed by partial transpose, PPT, dominates `Y`, and has
`Tr(Q) = |J| * Tr(Y)`. -/
theorem pinchRight {Y : Matrix (I × J) (I × J) ℂ} (hy : Y.PosSemidef) :
    ∃ Q : Matrix (I × J) (I × J) ℂ,
      Q.PosSemidef ∧ (partialTranspose Q).PosSemidef ∧ (Q - Y).PosSemidef ∧
        Q.trace = (Fintype.card J : ℂ) * Y.trace := by
  let P := pinchRightOp Y
  have hp : P.PosSemidef := Matrix.posSemidef_sum Finset.univ fun b _ =>
    hy.mul_mul_conjTranspose_same (projRight b)
  have hpt : partialTranspose P = P := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [partialTranspose, P, pinchRightOp_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  let Q := (Fintype.card J : ℝ) • P
  refine ⟨Q, hp.smul (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · have hsm : partialTranspose ((Fintype.card J : ℝ) • P) =
        (Fintype.card J : ℝ) • partialTranspose P := by ext i j; rfl
    rw [hsm, hpt]; exact hp.smul (Nat.cast_nonneg _)
  · have hdiff : Q - Y = (1 / 2 : ℝ) • ∑ a : J, ∑ b : J,
        (projRight a - projRight b) * Y * (projRight a - projRight b)ᴴ := by
      ext ⟨r, u⟩ ⟨s, v⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Q, P,
        pinchRightOp_apply, Complex.real_smul]
      have hterm (a b : J) :
          ((projRight a - projRight b : Matrix (I × J) (I × J) ℂ) * Y *
            (projRight a - projRight b : Matrix (I × J) (I × J) ℂ)ᴴ) (r, u) (s, v) =
            ((if u = a then (1 : ℂ) else 0) - (if u = b then 1 else 0)) *
            ((if v = a then (1 : ℂ) else 0) - (if v = b then 1 else 0)) * Y (r, u) (s, v) := by
        have hdiag (c d : J) :
            (projRight c - projRight d : Matrix (I × J) (I × J) ℂ) = diagonal (fun x : I × J =>
              (if x.2 = c then (1 : ℂ) else 0) - (if x.2 = d then 1 else 0)) := by
          ext x y; simp [projRight, diagonal_apply]; split_ifs <;> ring
        rw [hdiag a b, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Pi.star_apply]
        by_cases h1 : u = a <;> by_cases h2 : u = b <;> by_cases h3 : v = a <;>
          by_cases h4 : v = b <;> simp [h1, h2, h3, h4] <;> ring
      simp_rw [hterm]
      have hpull : (∑ a : J, ∑ b : J,
            ((if u = a then (1 : ℂ) else 0) - (if u = b then 1 else 0)) *
            ((if v = a then (1 : ℂ) else 0) - (if v = b then 1 else 0)) * Y (r, u) (s, v)) =
          (∑ a : J, ∑ b : J,
            ((if u = a then (1 : ℂ) else 0) - (if u = b then 1 else 0)) *
            ((if v = a then (1 : ℂ) else 0) - (if v = b then 1 else 0))) * Y (r, u) (s, v) := by
        simp_rw [← Finset.sum_mul]
      rw [hpull]
      have hsum : (∑ a : J, ∑ b : J,
            ((if u = a then (1 : ℂ) else 0) - (if u = b then 1 else 0)) *
            ((if v = a then (1 : ℂ) else 0) - (if v = b then 1 else 0))) =
            2 * ((if u = v then (Fintype.card J : ℂ) else 0) - 1) := by
        have exp (a b : J) :
            ((if u = a then (1 : ℂ) else 0) - (if u = b then 1 else 0)) *
            ((if v = a then (1 : ℂ) else 0) - (if v = b then 1 else 0)) =
            (if u = a ∧ v = a then 1 else 0) + (if u = b ∧ v = b then 1 else 0) -
            (if u = a ∧ v = b then 1 else 0) - (if u = b ∧ v = a then 1 else 0) := by
          split_ifs <;> simp_all
        simp_rw [exp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : (∑ a : J, ∑ _b : J, (if u = a ∧ v = a then (1 : ℂ) else 0)) =
            if u = v then (Fintype.card J : ℂ) else 0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          by_cases h : u = v
          · subst h; rw [show (if u = u then (Fintype.card J : ℂ) else 0) = (Fintype.card J : ℂ) by simp,
              Finset.sum_eq_single u]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · intro hu; exact absurd (Finset.mem_univ _) hu
          · rw [show (if u = v then (Fintype.card J : ℂ) else 0) = 0 by simp [h], Finset.sum_eq_zero]
            intro a _
            by_cases ha : u = a
            · subst ha; simp [Ne.symm h]
            · simp [ha]
        have s2 : (∑ _a : J, ∑ b : J, (if u = b ∧ v = b then (1 : ℂ) else 0)) =
            if u = v then (Fintype.card J : ℂ) else 0 := by
          rw [Finset.sum_comm]; exact s1
        have s3 : (∑ a : J, ∑ b : J, (if u = a ∧ v = b then (1 : ℂ) else 0)) = 1 := by
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v] <;> simp (config := { contextual := true }) [eq_comm]
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
          · intro hu; exact absurd (Finset.mem_univ _) hu
        have s4 : (∑ a : J, ∑ b : J, (if u = b ∧ v = a then (1 : ℂ) else 0)) = 1 := by
          rw [Finset.sum_comm]; exact s3
        rw [s1, s2, s3, s4]; ring
      rw [hsum]
      by_cases h : u = v
      · simp [h]; ring
      · simp [h]
    rw [hdiff]
    refine (Matrix.posSemidef_sum Finset.univ fun a _ =>
      Matrix.posSemidef_sum Finset.univ fun b _ =>
        hy.mul_mul_conjTranspose_same (projRight a - projRight b)).smul (by norm_num)
  · simp [Q, P, trace, pinchRightOp_apply, Complex.real_smul, Finset.mul_sum]

/-- Universal minimum-dimension PPT domination: every bipartite PSD matrix `Y` is dominated by
a PPT matrix `Q ≥ Y` with trace `(min |I| |J|) * Tr(Y)`. -/
theorem ppt_domination_min_dim {Y : Matrix (I × J) (I × J) ℂ} (hy : Y.PosSemidef) :
    ∃ Q : Matrix (I × J) (I × J) ℂ,
      Q.PosSemidef ∧ (partialTranspose Q).PosSemidef ∧ (Q - Y).PosSemidef ∧
        Q.trace = ((min (Fintype.card I) (Fintype.card J) : ℕ) : ℂ) * Y.trace := by
  rcases le_total (Fintype.card I) (Fintype.card J) with h | h
  · rw [Nat.min_eq_left h]; exact pinchLeft hy
  · rw [Nat.min_eq_right h]; exact pinchRight hy

/-! ### Bounded Decomposable Cone & Hahn–Banach Primal-State Extraction -/

/-- The bounded decomposable cone `C_t = {P^{T₂} + Q | P ≥ 0, 0 ≤ Q ≤ t • 1}`. -/
def decomposableCone (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (t : ℝ) : Set ((I × J) → (I × J) → ℂ) :=
  {M | ∃ P Q : Matrix (I × J) (I × J) ℂ,
    P.PosSemidef ∧ Q.PosSemidef ∧ (t • (1 : Matrix (I × J) (I × J) ℂ) - Q).PosSemidef ∧
    partialTranspose P + Q = M}

lemma posSemidef_isClosed :
    IsClosed {M : ι → ι → ℂ | Matrix.PosSemidef (Matrix.of M)} := by
  have heq : {M : ι → ι → ℂ | Matrix.PosSemidef (Matrix.of M)} =
      (⋂ i : ι, ⋂ j : ι, {M : ι → ι → ℂ | star (M j i) = M i j}) ∩
      (⋂ v : ι → ℂ, {M : ι → ι → ℂ | 0 ≤ (star v ⬝ᵥ (Matrix.of M) *ᵥ v).re ∧
        (star v ⬝ᵥ (Matrix.of M) *ᵥ v).im = 0}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hpos⟩
      refine ⟨fun i j => hH.apply i j, fun v => ?_⟩
      exact ⟨(Complex.nonneg_iff.mp (hpos v)).1, (Complex.nonneg_iff.mp (hpos v)).2.symm⟩
    · rintro ⟨hH, hpos⟩
      refine ⟨Matrix.IsHermitian.ext fun i j => hH i j, fun v => ?_⟩
      exact Complex.nonneg_iff.mpr ⟨(hpos v).1, (hpos v).2.symm⟩
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun v => ?_
    have hcont : Continuous (fun M : ι → ι → ℂ => star v ⬝ᵥ (Matrix.of M) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      fun_prop
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
      (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)

lemma posSemidef_entry_norm_le {Q : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hq : Q.PosSemidef) (hb : (t • (1 : Matrix ι ι ℂ) - Q).PosSemidef) (i j : ι) :
    ‖Q i j‖ ≤ t := by
  have hdiag (k : ι) : 0 ≤ (Q k k).re ∧ (Q k k).re ≤ t := by
    have h1 := (Complex.nonneg_iff.mp (hq.dotProduct_mulVec_nonneg (Pi.single k 1))).1
    have h2 := (Complex.nonneg_iff.mp (hb.dotProduct_mulVec_nonneg (Pi.single k 1))).1
    have hs1 : star (Pi.single k (1 : ℂ)) ⬝ᵥ Q *ᵥ Pi.single k (1 : ℂ) = Q k k := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hs2 : star (Pi.single k (1 : ℂ)) ⬝ᵥ (t • (1 : Matrix ι ι ℂ) - Q) *ᵥ Pi.single k (1 : ℂ) =
        (t : ℂ) - Q k k := by
      simp [dotProduct, mulVec, Pi.single_apply, Complex.real_smul]
    rw [hs1] at h1
    rw [hs2, Complex.sub_re, Complex.ofReal_re] at h2
    exact ⟨h1, by linarith⟩
  have hcs : ‖Q i j‖ ^ 2 ≤ (Q i i).re * (Q j j).re := by
    by_cases h0 : Q i j = 0
    · rw [h0, norm_zero]; norm_num; exact mul_nonneg (hdiag i).1 (hdiag j).1
    · let c : ℂ := Q i j / (‖Q i j‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        simp [c, div_self (norm_pos_iff.mpr h0).ne']
      have hpos : (‖Q i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      have hmul : star c * Q i j = (‖Q i j‖ : ℂ) := by
        unfold c
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', sq, mul_div_cancel_right₀ _ hpos]
      have hHerm : Q j i = star (Q i j) := (hq.isHermitian.apply j i).symm
      have hmul' : c * Q j i = (‖Q i j‖ : ℂ) := by
        have := congrArg star hmul
        simpa [star_mul, hHerm, mul_comm] using this
      have hcc : star c * c = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hc_norm]; simp
      have hquad (s : ℝ) : 0 ≤ s ^ 2 * (Q i i).re - 2 * s * ‖Q i j‖ + (Q j j).re := by
        let v : ι → ℂ := ((s : ℂ) * c) • Pi.single i 1 - Pi.single j 1
        have hv := (Complex.nonneg_iff.mp (hq.dotProduct_mulVec_nonneg v)).1
        have hmv (k : ι) : (Q *ᵥ v) k = (s : ℂ) * c * Q k i - Q k j := by
          simp [v, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
        have hcalc : star v ⬝ᵥ Q *ᵥ v =
            ((s : ℂ) ^ 2) * Q i i - 2 * (s : ℂ) * (‖Q i j‖ : ℂ) + Q j j := by
          have hstar (k : ι) : star v k =
              (if k = i then (s : ℂ) * star c else 0) - (if k = j then 1 else 0) := by
            simp only [Pi.star_apply, v, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul, star_sub]
            by_cases hki : k = i <;> by_cases hkj : k = j
            · subst hki; subst hkj; simp
            · subst hki; simp [hkj]
            · subst hkj; simp [hki]
            · simp [hki, hkj]
          simp only [dotProduct, hstar, hmv, sub_mul, ite_mul, zero_mul, one_mul,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          calc
            (s : ℂ) * star c * ((s : ℂ) * c * Q i i - Q i j) - ((s : ℂ) * c * Q j i - Q j j)
                = ((s : ℂ) ^ 2) * (star c * c) * Q i i - (s : ℂ) * (star c * Q i j) -
                    (s : ℂ) * (c * Q j i) + Q j j := by ring
            _ = ((s : ℂ) ^ 2) * Q i i - 2 * (s : ℂ) * (‖Q i j‖ : ℂ) + Q j j := by
                rw [hcc, hmul, hmul']; ring
        rw [hcalc] at hv
        have hsq : ((s : ℂ) ^ 2) = ((s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hsq] at hv
        have hre : (((s ^ 2 : ℝ) : ℂ) * Q i i - 2 * (s : ℂ) * (‖Q i j‖ : ℂ) + Q j j).re =
            s ^ 2 * (Q i i).re - 2 * s * ‖Q i j‖ + (Q j j).re := by
          simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, mul_zero]
        linarith
      by_cases hii : (Q i i).re = 0
      · have h2 := hquad (1 + (Q j j).re / (2 * ‖Q i j‖))
        have hnp : 0 < ‖Q i j‖ := norm_pos_iff.mpr h0
        rw [hii, mul_zero, zero_sub] at h2
        have hmul2 : 2 * (1 + (Q j j).re / (2 * ‖Q i j‖)) * ‖Q i j‖ = 2 * ‖Q i j‖ + (Q j j).re := by
          field_simp
        linarith
      · have hiip : 0 < (Q i i).re := lt_of_le_of_ne (hdiag i).1 (Ne.symm hii)
        have h2 := hquad (‖Q i j‖ / (Q i i).re)
        have hsimp : (‖Q i j‖ / (Q i i).re) ^ 2 * (Q i i).re -
            2 * (‖Q i j‖ / (Q i i).re) * ‖Q i j‖ + (Q j j).re =
            ((Q i i).re * (Q j j).re - ‖Q i j‖ ^ 2) / (Q i i).re := by
          field_simp; ring
        rw [hsimp, div_nonneg_iff] at h2
        rcases h2 with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
  have hle : ‖Q i j‖ ^ 2 ≤ t ^ 2 := by
    calc ‖Q i j‖ ^ 2 ≤ (Q i i).re * (Q j j).re := hcs
      _ ≤ t * t := mul_le_mul (hdiag i).2 (hdiag j).2 (hdiag j).1 ht
      _ = t ^ 2 := (sq t).symm
  nlinarith [norm_nonneg (Q i j)]

lemma decomposableCone_convex (t : ℝ) : Convex ℝ (decomposableCone I J t) := by
  rintro M₁ ⟨P₁, Q₁, hp₁, hq₁, hb₁, rfl⟩ M₂ ⟨P₂, Q₂, hp₂, hq₂, hb₂, rfl⟩ a b ha hb hab
  refine ⟨a • P₁ + b • P₂, a • Q₁ + b • Q₂,
    (hp₁.smul ha).add (hp₂.smul hb), (hq₁.smul ha).add (hq₂.smul hb), ?_, ?_⟩
  · have he : t • (1 : Matrix (I × J) (I × J) ℂ) - (a • Q₁ + b • Q₂) =
        a • (t • 1 - Q₁) + b • (t • 1 - Q₂) := by
      have h1 : (a * t) • (1 : Matrix (I × J) (I × J) ℂ) + (b * t) • (1 : Matrix (I × J) (I × J) ℂ) =
          t • (1 : Matrix (I × J) (I × J) ℂ) := by
        rw [← add_smul, ← add_mul, hab, one_mul]
      rw [smul_sub, smul_sub, smul_smul, smul_smul, ← h1]
      abel
    rw [he]
    exact (hb₁.smul ha).add (hb₂.smul hb)
  · funext i j
    change (partialTranspose (a • P₁ + b • P₂) + (a • Q₁ + b • Q₂)) i j =
      (a • (partialTranspose P₁ + Q₁) + b • (partialTranspose P₂ + Q₂)) i j
    simp only [Matrix.add_apply, Matrix.smul_apply, partialTranspose, Complex.real_smul]
    ring

lemma decomposableCone_isClosed {t : ℝ} (ht : 0 ≤ t) :
    IsClosed (decomposableCone I J t) := by
  let Kt : Set ((I × J) → (I × J) → ℂ) :=
    {Q | Matrix.PosSemidef (Matrix.of Q) ∧
      Matrix.PosSemidef (t • (1 : Matrix (I × J) (I × J) ℂ) - Matrix.of Q)}
  have hKt_closed : IsClosed Kt := by
    have h1 : IsClosed {Q : (I × J) → (I × J) → ℂ | Matrix.PosSemidef (Matrix.of Q)} :=
      posSemidef_isClosed
    have h2 : IsClosed {Q : (I × J) → (I × J) → ℂ |
        Matrix.PosSemidef (Matrix.of (fun i j =>
          (t • (1 : Matrix (I × J) (I × J) ℂ)) i j - Q i j))} := by
      refine posSemidef_isClosed.preimage ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact continuous_const.sub ((continuous_apply j).comp (continuous_apply i))
    exact h1.inter h2
  have hKt_compact : IsCompact Kt := by
    let B : Set ((I × J) → (I × J) → ℂ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) t
    have hB_compact : IsCompact B :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 t
    refine hB_compact.of_isClosed_subset hKt_closed ?_
    rintro Q ⟨hq, hb⟩ i _ j _
    simpa [Metric.mem_closedBall, dist_zero_right] using posSemidef_entry_norm_le ht hq hb i j
  have hpt_cont : Continuous (fun M : (I × J) → (I × J) → ℂ =>
      (fun (i j : I × J) => M (i.1, j.2) (j.1, i.2))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply (j.1, i.2)).comp (continuous_apply (i.1, j.2))
  have hPtPSD_closed : IsClosed {X : (I × J) → (I × J) → ℂ |
      Matrix.PosSemidef (partialTranspose (Matrix.of X))} :=
    posSemidef_isClosed.preimage hpt_cont
  refine IsSeqClosed.isClosed fun Mseq M hmem hlim => ?_
  choose Pseq Qseq hP hQ hB hEq using hmem
  let QseqF : ℕ → (I × J) → (I × J) → ℂ := fun n i j => Qseq n i j
  obtain ⟨Q, hQ_mem, φ, hφ_mono, hQ_lim⟩ :=
    hKt_compact.tendsto_subseq (x := QseqF) (fun n => ⟨hQ n, hB n⟩)
  have hM_sub : Filter.Tendsto (Mseq ∘ φ) Filter.atTop (nhds M) :=
    hlim.comp hφ_mono.tendsto_atTop
  have hdiff_lim : Filter.Tendsto (fun n => Mseq (φ n) - QseqF (φ n))
      Filter.atTop (nhds (M - Q)) :=
    hM_sub.sub hQ_lim
  have hdiff_mem : ∀ n, Matrix.PosSemidef
      (partialTranspose (Matrix.of (Mseq (φ n) - QseqF (φ n)))) := by
    intro n
    have h1 : Matrix.of (Mseq (φ n) - QseqF (φ n)) = partialTranspose (Pseq (φ n)) := by
      ext i j
      have he := congrFun (congrFun (hEq (φ n)) i) j
      simp only [Matrix.of_apply, Pi.sub_apply, Matrix.add_apply, QseqF] at he ⊢
      rw [← he]; ring
    rw [h1, partialTranspose_involutive]
    exact hP (φ n)
  have hP_lim : Matrix.PosSemidef (partialTranspose (Matrix.of (M - Q))) :=
    hPtPSD_closed.mem_of_tendsto hdiff_lim (Filter.Eventually.of_forall hdiff_mem)
  refine ⟨partialTranspose (Matrix.of (M - Q)), Matrix.of Q, hP_lim, hQ_mem.1, hQ_mem.2, ?_⟩
  funext i j
  rw [partialTranspose_involutive]
  simp [Matrix.of_apply]

/-- Exact finite-dimensional Hahn–Banach primal-state extraction:
if a Hermitian operator `H` lies outside the bounded decomposable cone `C_t` (`t ≥ 0`),
there exists a density matrix `R` (`R ≥ 0, Tr R = 1`) whose negativity and `H`-pairing satisfy
`t * ((‖R^{T₂}‖₁ - 1) / 2) < -Re Tr(H R^{T₂})`. -/
theorem exists_state_of_not_mem_decomposableCone
    {H : Matrix (I × J) (I × J) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (hnot : (H : (I × J) → (I × J) → ℂ) ∉ decomposableCone I J t) :
    ∃ R : Matrix (I × J) (I × J) ℂ,
      R.PosSemidef ∧ R.trace = 1 ∧
      t * ((traceNorm (partialTranspose R) - 1) / 2) < -(H * partialTranspose R).trace.re := by
  obtain ⟨f, u, hfu, huH⟩ :=
    geometric_hahn_banach_closed_point (decomposableCone_convex t) (decomposableCone_isClosed ht) hnot
  -- Represent `f : ((I × J) → (I × J) → ℂ) →L[ℝ] ℝ` as `M ↦ Re Tr(W * M)`
  let Emat (i j : I × J) (c : ℂ) : (I × J) → (I × J) → ℂ :=
    fun r s => if r = i ∧ s = j then c else 0
  let W : Matrix (I × J) (I × J) ℂ :=
    Matrix.of fun j i => ⟨f (Emat i j 1), -f (Emat i j Complex.I)⟩
  have hf_eq (M : Matrix (I × J) (I × J) ℂ) : f M = (W * M).trace.re := by
    have hdecomp : (M : (I × J) → (I × J) → ℂ) =
        ∑ i : I × J, ∑ j : I × J, ((M i j).re • Emat i j 1 + (M i j).im • Emat i j Complex.I) := by
      funext r s
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Emat, Complex.real_smul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp [Complex.re_add_im]
        · intro j _ hj; simp [Ne.symm hj]
        · intro hs; exact absurd (Finset.mem_univ _) hs
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Complex.mul_re, W, Matrix.of_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  -- Symmetrize `W` to Hermitian `X₀ = (1/2) • (W + Wᴴ)`
  let X₀ : Matrix (I × J) (I × J) ℂ := (1 / 2 : ℝ) • (W + Wᴴ)
  have hX₀_herm : X₀.IsHermitian := by
    unfold X₀
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm]
    simp
  have hf_herm {M : Matrix (I × J) (I × J) ℂ} (hM : M.IsHermitian) :
      f M = (X₀ * M).trace.re := by
    have h1 : (Wᴴ * M).trace.re = (W * M).trace.re := by
      have hc : (Wᴴ * M).trace = star (W * M).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hM.eq, trace_mul_comm]
      rw [hc, Complex.star_def, Complex.conj_re]
    rw [hf_eq]
    unfold X₀
    rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, h1]
    ring
  -- Define `R₀ = -partialTranspose X₀` and prove `R₀.PosSemidef`
  let R₀ : Matrix (I × J) (I × J) ℂ := -partialTranspose X₀
  have hR₀_herm : R₀.IsHermitian := (partialTranspose_isHermitian hX₀_herm).neg
  have hR₀_psd : R₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hR₀_herm, fun v => ?_⟩
    have hreal : (star v ⬝ᵥ R₀ *ᵥ v).im = 0 := by
      have hc : star (star v ⬝ᵥ R₀ *ᵥ v) = star v ⬝ᵥ R₀ *ᵥ v := by
        simp only [dotProduct, mulVec, star_sum, star_mul, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [hR₀_herm.apply i j]; ring
      exact Complex.conj_eq_iff_im.mp hc
    rw [Complex.nonneg_iff]
    refine ⟨?_, hreal.symm⟩
    by_contra hneg
    push Not at hneg
    let val : ℝ := -(star v ⬝ᵥ R₀ *ᵥ v).re
    have hval_pos : 0 < val := by linarith
    let P₀ : Matrix (I × J) (I × J) ℂ := vecMulVec v (star v)
    have hP₀_psd : P₀.PosSemidef := posSemidef_vecMulVec_self_star v
    have hP₀_eval : (X₀ * partialTranspose P₀).trace.re = val := by
      have h1 : (X₀ * partialTranspose P₀).trace = -(R₀ * P₀).trace := by
        rw [← partialTranspose_trace_mul, partialTranspose_involutive]
        change (partialTranspose X₀ * P₀).trace = -((-partialTranspose X₀) * P₀).trace
        simp [Matrix.trace_neg]
      have h2 : (R₀ * P₀).trace = star v ⬝ᵥ R₀ *ᵥ v := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P₀, vecMulVec_apply,
          dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [h1, h2, Complex.neg_re]
    let r : ℝ := (|u| + 1) / val
    have hr_nonneg : 0 ≤ r := div_nonneg (by positivity) hval_pos.le
    have hmem : (partialTranspose (r • P₀) : (I × J) → (I × J) → ℂ) ∈ decomposableCone I J t := by
      refine ⟨r • P₀, 0, hP₀_psd.smul hr_nonneg, Matrix.PosSemidef.zero, ?_, by simp⟩
      simpa using Matrix.PosSemidef.one.smul ht
    have hlt := hfu _ hmem
    have hf_eval : f (partialTranspose (r • P₀)) = r * val := by
      have hHermP : (partialTranspose (r • P₀)).IsHermitian :=
        partialTranspose_isHermitian (hP₀_psd.smul hr_nonneg).isHermitian
      rw [hf_herm hHermP]
      have hsm : partialTranspose (r • P₀) = r • partialTranspose P₀ := by ext i j; rfl
      rw [hsm, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hP₀_eval]
    rw [hf_eval] at hlt
    have hrval : r * val = |u| + 1 := div_mul_cancel₀ _ hval_pos.ne'
    have hule : u ≤ |u| := le_abs_self u
    linarith
  -- Evaluate `f` on `Q₀ = t • cfc (if x < 0 then 1 else 0) (pt R₀)` and on `H`
  let X := partialTranspose R₀
  have hX_herm : X.IsHermitian := partialTranspose_isHermitian hR₀_psd.isHermitian
  have hX₀_eq : X₀ = -X := by
    unfold X R₀
    have hneg : partialTranspose (-partialTranspose X₀) = -partialTranspose (partialTranspose X₀) := by
      ext i j; simp [partialTranspose]
    rw [hneg, partialTranspose_involutive, neg_neg]
  let g : ℝ → ℝ := fun x => if x < 0 then 1 else 0
  have hgc := (Matrix.finite_real_spectrum (A := X)).continuousOn g
  let Q₀ : Matrix (I × J) (I × J) ℂ := t • cfc g X
  have hQ₀_psd : Q₀.PosSemidef := by
    refine (nonneg_iff_posSemidef.mp ?_).smul ht
    apply cfc_nonneg; intro x _; simp [g]; split <;> norm_num
  have hQ₀_ub : (t • (1 : Matrix (I × J) (I × J) ℂ) - Q₀).PosSemidef := by
    have he : t • (1 : Matrix (I × J) (I × J) ℂ) - Q₀ = t • (1 - cfc g X) := by
      unfold Q₀; rw [smul_sub]
    rw [he]
    refine (nonneg_iff_posSemidef.mp ?_).smul ht
    rw [← cfc_one ℝ X hX_herm.isSelfAdjoint, ← cfc_sub 1 g X (hg := hgc)]
    apply cfc_nonneg; intro x _; simp [g]; split <;> norm_num
  have hQ₀_mem : (Q₀ : (I × J) → (I × J) → ℂ) ∈ decomposableCone I J t := by
    refine ⟨0, Q₀, Matrix.PosSemidef.zero, hQ₀_psd, hQ₀_ub, ?_⟩
    ext i j; simp [partialTranspose]
  have hsep : f Q₀ < f H := lt_trans (hfu _ hQ₀_mem) huH
  rw [hf_herm hQ₀_psd.isHermitian, hf_herm hH, hX₀_eq] at hsep
  have hLHS : ((-X) * Q₀).trace.re = t * ((traceNorm X - X.trace.re) / 2) := by
    have hmul_g : (fun x : ℝ => (-id x) * g x) = (fun x : ℝ => (|x| - x) / 2) := by
      funext x; simp only [g, id]
      split_ifs with hx
      · rw [abs_of_neg hx]; ring
      · rw [abs_of_nonneg (not_lt.mp hx)]; ring
    have hcfc := cfc_mul (fun x : ℝ => -id x) g X (by fun_prop) hgc
    rw [hmul_g, cfc_neg, cfc_id ℝ X hX_herm.isSelfAdjoint] at hcfc
    have hcfc2 : cfc (fun x : ℝ => (|x| - x) / 2) X =
        (1 / 2 : ℝ) • (cfc (fun x : ℝ => |x|) X - X) := by
      have hfun : (fun x : ℝ => (|x| - x) / 2) = fun x : ℝ => (1 / 2 : ℝ) * (|x| - id x) := by
        funext x; simp [id]; ring
      rw [hfun, cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ => |x| - id x) X (by fun_prop),
        cfc_sub (fun x : ℝ => |x|) id X (by fun_prop) (by fun_prop),
        cfc_id ℝ X hX_herm.isSelfAdjoint]
    have hXQ : (-X) * Q₀ = t • ((1 / 2 : ℝ) • (cfc (fun x : ℝ => |x|) X - X)) := by
      unfold Q₀
      rw [Matrix.mul_smul, ← hcfc, hcfc2]
    rw [hXQ, trace_smul, trace_smul, trace_sub]
    have htn : (cfc (fun x : ℝ => |x|) X).trace.re = traceNorm X := by
      unfold traceNorm; rw [cfc_abs_eq_sqrt_conjTranspose_mul hX_herm]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, htn]
    ring
  have hRHS : ((-X) * H).trace.re = -(H * X).trace.re := by
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm]
  rw [hLHS, hRHS] at hsep
  -- Prove `0 < R₀.trace.re`
  have hneg_nonneg : 0 ≤ (traceNorm X - X.trace.re) / 2 := by
    have hle := traceNorm_dual_le hX_herm
      (by rw [show (1 : Matrix (I × J) (I × J) ℂ) + 1 = (2 : ℝ) • 1 by rw [two_smul]]
          exact Matrix.PosSemidef.one.smul (by norm_num))
      (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    rw [one_mul] at hle; linarith
  have hRHS_pos : 0 < -(H * X).trace.re :=
    lt_of_le_of_lt (mul_nonneg ht hneg_nonneg) hsep
  have hR₀_ne : R₀ ≠ 0 := by
    intro h0
    have hX0 : X = 0 := by unfold X; rw [h0]; ext i j; rfl
    rw [hX0, Matrix.mul_zero, trace_zero, Complex.zero_re, neg_zero] at hRHS_pos
    exact lt_irrefl 0 hRHS_pos
  have htr_ne : R₀.trace ≠ 0 := fun h0 => hR₀_ne (hR₀_psd.trace_eq_zero_iff.mp h0)
  have htr_re_pos : 0 < R₀.trace.re := by
    have hnn := Complex.nonneg_iff.mp hR₀_psd.trace_nonneg
    refine lt_of_le_of_ne hnn.1 fun h0 => htr_ne ?_
    exact Complex.ext h0.symm hnn.2.symm
  -- Normalize `R = (R₀.trace.re)⁻¹ • R₀`
  let s : ℝ := R₀.trace.re
  let R : Matrix (I × J) (I × J) ℂ := s⁻¹ • R₀
  have hR_psd : R.PosSemidef := hR₀_psd.smul (inv_nonneg.mpr htr_re_pos.le)
  have hR_tr : R.trace = 1 := by
    have htr_eq : R₀.trace = (s : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hR₀_psd.trace_nonneg).2.symm
    rw [show R = s⁻¹ • R₀ from rfl, trace_smul, htr_eq, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr htr_re_pos.ne')]
  have hptR : partialTranspose R = s⁻¹ • X := by ext i j; rfl
  have htn_scale : traceNorm (partialTranspose R) = s⁻¹ * traceNorm X := by
    rw [hptR]
    have h1 : (s⁻¹ • X)ᴴ * (s⁻¹ • X) = (s⁻¹ ^ 2 : ℝ) • (Xᴴ * X) := by
      rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    have h2 : CFC.sqrt ((s⁻¹ ^ 2 : ℝ) • (Xᴴ * X)) = s⁻¹ • CFC.sqrt (Xᴴ * X) := by
      apply CFC.sqrt_unique
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
          CFC.sqrt_mul_sqrt_self (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).nonneg]
      · exact Matrix.nonneg_iff_posSemidef.mpr
          ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).smul (inv_nonneg.mpr htr_re_pos.le))
    unfold traceNorm
    rw [h1, h2, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hX_tr : X.trace.re = s := by
    unfold X; rw [partialTranspose_trace]
  refine ⟨R, hR_psd, hR_tr, ?_⟩
  rw [htn_scale, hptR, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hscale := mul_lt_mul_of_pos_left hsep (inv_pos.mpr htr_re_pos)
  rw [hX_tr] at hscale
  have hsimp : s⁻¹ * (t * ((traceNorm X - s) / 2)) = t * ((s⁻¹ * traceNorm X - 1) / 2) := by
    have hsne : s ≠ 0 := htr_re_pos.ne'
    field_simp [hsne]
  rw [hsimp] at hscale
  linarith

end NousLib.BipartitePinchingRepair
