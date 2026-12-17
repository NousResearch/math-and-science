import Mathlib
/-!
# Bipartite Partial Transpose & Hermitian Spectral Certificates

General, dimension-parametric primitives for bipartite complex matrices:
- Second-subsystem and first-subsystem partial transposition (`partialTranspose`,
  `partialTranspose₁`), involutivity, Hermiticity preservation, Kronecker action,
  local unitary equivariance, and product-isometry padding.
- Hermitian operator absolute value (`cfc (fun t : ℝ => |t|) X`) certified via
  PSD square roots, spectral decomposition, and `CFC.sqrt (Xᴴ * X)`.
- Pure-state partial-transpose square factorization and universal pure-state
  bi-negativity positivity (`pure_binegativity_posSemidef`, ADVW Lemma 6).
- `2 × 2` Hermitian trace-determinant positivity (`posSemidef_fin_two_of_trace_det`,
  `posDef_fin_two_of_trace_det`) and full-rank signed SVD (`signedSVD_fin_two`).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace NousLib.BipartitePartialTranspose

variable {I J K L : Type*}

/-- Partial transpose on the second subsystem: `(A ⊗ₖ B)^{T₂} = A ⊗ₖ Bᵀ`. -/
def partialTranspose (X : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- Partial transpose on the first subsystem: `(A ⊗ₖ B)^{T₁} = Aᵀ ⊗ₖ B`. -/
def partialTranspose₁ (X : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  fun i j => X (j.1, i.2) (i.1, j.2)

@[simp]
theorem partialTranspose_involutive (X : Matrix (I × J) (I × J) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  rfl

@[simp]
theorem partialTranspose₁_involutive (X : Matrix (I × J) (I × J) ℂ) :
    partialTranspose₁ (partialTranspose₁ X) = X := by
  ext i j
  rfl

theorem partialTranspose₁_eq_transpose_partialTranspose (X : Matrix (I × J) (I × J) ℂ) :
    partialTranspose₁ X = (partialTranspose X)ᵀ := rfl

theorem partialTranspose_transpose (X : Matrix (I × J) (I × J) ℂ) :
    partialTranspose Xᵀ = (partialTranspose X)ᵀ := rfl

theorem partialTranspose_add (A B : Matrix (I × J) (I × J) ℂ) :
    partialTranspose (A + B) = partialTranspose A + partialTranspose B := rfl

theorem partialTranspose_smul (c : ℂ) (A : Matrix (I × J) (I × J) ℂ) :
    partialTranspose (c • A) = c • partialTranspose A := rfl

theorem partialTranspose_isHermitian {X : Matrix (I × J) (I × J) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => hX.apply (i.1, j.2) (j.1, i.2)

theorem partialTranspose₁_isHermitian {X : Matrix (I × J) (I × J) ℂ} (hX : X.IsHermitian) :
    (partialTranspose₁ X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => hX.apply (j.1, i.2) (i.1, j.2)

theorem partialTranspose_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

/-- Local conjugation equivariance of partial transpose in arbitrary finite dimensions. -/
theorem partialTranspose_conj_local [Fintype I] [Fintype J]
    (U : Matrix I I ℂ) (W : Matrix J J ℂ) (A : Matrix (I × J) (I × J) ℂ) :
    partialTranspose ((U ⊗ₖ Wᴴᵀ)ᴴ * A * (U ⊗ₖ Wᴴᵀ)) =
      (U ⊗ₖ W)ᴴ * partialTranspose A * (U ⊗ₖ W) := by
  have hprod (P X : Matrix (I × J) (I × J) ℂ) (i j : I × J) :
      (Pᴴ * X * P) i j = ∑ k : I × J, ∑ l : I × J, star (P l i) * X l k * P k j := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨c, d⟩
  change ((U ⊗ₖ Wᴴᵀ)ᴴ * A * (U ⊗ₖ Wᴴᵀ)) (a, d) (c, b) = _
  rw [hprod, hprod]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k => ∑ l, star ((U ⊗ₖ W) (k, l) (a, b)) *
      partialTranspose A (k, l) (i, j) * (U ⊗ₖ W) (i, j) (c, d))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [kronecker_apply, transpose_apply, conjTranspose_apply, partialTranspose,
    star_mul, star_star]
  ring

/-- Isometric coordinate embedding matrix induced by an injection `f : I ↪ J`. -/
def embedIso [DecidableEq J] (f : I ↪ J) : Matrix J I ℂ :=
  of fun i j => if f j = i then 1 else 0

/-- Isometric padding `A ↦ (embedIso f) * A * (embedIso f)ᴴ`. -/
def padIso [Fintype I] [DecidableEq J] (f : I ↪ J) (A : Matrix I I ℂ) : Matrix J J ℂ :=
  embedIso f * A * (embedIso f)ᴴ

theorem embedIso_isometry [Fintype J] [DecidableEq I] [DecidableEq J] (f : I ↪ J) :
    (embedIso f)ᴴ * embedIso f = 1 := by
  ext i j
  rw [Matrix.one_apply]
  simp [embedIso, Matrix.mul_apply, f.injective.eq_iff, eq_comm]

theorem padIso_mul [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : I ↪ J) (A B : Matrix I I ℂ) :
    padIso f A * padIso f B = padIso f (A * B) := by
  unfold padIso
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (embedIso f)ᴴ (embedIso f), embedIso_isometry, Matrix.one_mul]

set_option maxHeartbeats 1800000 in
theorem partialTranspose_padIso [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq L]
    (f : I ↪ K) (g : J ↪ L) (A : Matrix (I × J) (I × J) ℂ) :
    partialTranspose (padIso (f.prodMap g) A) = padIso (f.prodMap g) (partialTranspose A) := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  have ep (a : I) (b : J) : (f.prodMap g) (a, b) = (f a, g b) := rfl
  have form (X : Matrix (I × J) (I × J) ℂ) (r s : K × L) :
      padIso (f.prodMap g) X r s = ∑ a : I × J, ∑ b : I × J,
        embedIso (f.prodMap g) r b * X b a * star (embedIso (f.prodMap g) s a) := by
    unfold padIso
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  change padIso (f.prodMap g) A (i, l) (k, j) = padIso (f.prodMap g) (partialTranspose A) (i, j) (k, l)
  rw [form, form]
  have et (a : I) (b : J) (x : K) (y : L) :
      embedIso (f.prodMap g) (x, y) (a, b) = (if f a = x ∧ g b = y then 1 else 0) := by
    simp [embedIso, ep]
  simp only [Fintype.sum_prod_type, et, partialTranspose]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  by_cases ha : f a = k <;> by_cases hb : f b = i <;> by_cases hc : g c = l <;>
    by_cases hd : g d = j <;> simp [ha, hb, hc, hd]

/-- Hermitian operator absolute-value certificate via a PSD square root of `X * X`. -/
theorem cfc_abs_eq_of_posSemidef_sq [Fintype I] [DecidableEq I] {X B : Matrix I I ℂ}
    (hx : X.IsHermitian) (hb : B.PosSemidef) (hs : B * B = X * X) :
    cfc (fun t : ℝ => |t|) X = B := by
  rw [show (fun t : ℝ => |t|) = (fun t : ℝ => ‖t‖) from funext fun t => (Real.norm_eq_abs t).symm,
      ← CFC.abs_eq_cfc_norm X hx.isSelfAdjoint]
  change CFC.sqrt (star X * X) = B
  rw [hx.isSelfAdjoint]
  exact CFC.sqrt_unique hs (Matrix.nonneg_iff_posSemidef.mpr hb)

/-- Operator absolute value agrees with the spectral eigenvalue absolute value. -/
theorem cfc_abs_eq_spectral [Fintype I] [DecidableEq I] {X : Matrix I I ℂ} (hx : X.IsHermitian) :
    cfc (fun t : ℝ => |t|) X =
      (hx.eigenvectorUnitary : Matrix I I ℂ) *
      diagonal (fun i => ((|hx.eigenvalues i| : ℝ) : ℂ)) *
      (hx.eigenvectorUnitary : Matrix I I ℂ)ᴴ := by
  rw [hx.cfc_eq (f := fun t : ℝ => |t|)]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def, Matrix.mul_assoc]
  rfl

/-- Operator absolute value equals `CFC.sqrt (Xᴴ * X)`. -/
theorem cfc_abs_eq_sqrt_conjTranspose_mul [Fintype I] [DecidableEq I]
    {X : Matrix I I ℂ} (hx : X.IsHermitian) :
    cfc (fun t : ℝ => |t|) X = CFC.sqrt (Xᴴ * X) := by
  rw [show (fun t : ℝ => |t|) = (fun t : ℝ => ‖t‖) from funext fun t => (Real.norm_eq_abs t).symm,
      ← CFC.abs_eq_cfc_norm X hx.isSelfAdjoint]
  rfl

/-- A PSD matrix with trivial `mulVec` kernel is strictly positive definite. -/
theorem posDef_of_posSemidef_ker_trivial [Fintype I] {A : Matrix I I ℂ}
    (hA : A.PosSemidef) (hker : ∀ v : I → ℂ, A *ᵥ v = 0 → v = 0) : A.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hA.isHermitian, fun v hv => ?_⟩
  refine lt_of_le_of_ne (hA.dotProduct_mulVec_nonneg v) fun hzero => hv ?_
  exact hker v (hA.dotProduct_mulVec_zero_iff.mp hzero.symm)

/-- Reshaping a bipartite vector `x : I × J → ℂ` as an `I × J` matrix. -/
def ketMatrix (x : I × J → ℂ) : Matrix I J ℂ := of fun i j => x (i, j)

/-- Pure-state partial-transpose square factors as a Kronecker product of Gram matrices. -/
theorem pure_partialTranspose_sq [Fintype I] [Fintype J] (x : I × J → ℂ) :
    partialTranspose (vecMulVec x (star x)) * partialTranspose (vecMulVec x (star x)) =
      (ketMatrix x * (ketMatrix x)ᴴ) ⊗ₖ ((ketMatrix x)ᴴ * ketMatrix x) := by
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [partialTranspose, vecMulVec_apply, Pi.star_apply, ketMatrix,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  ring

set_option maxHeartbeats 1800000 in
/-- Universal pure-state bi-negativity positivity (ADVW 2002 Lemma 6) in all finite dimensions. -/
theorem pure_binegativity_posSemidef [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : I × J → ℂ) :
    (partialTranspose (cfc (fun t : ℝ => |t|)
      (partialTranspose (vecMulVec x (star x))))).PosSemidef := by
  let U := ketMatrix x * (ketMatrix x)ᴴ
  let V := (ketMatrix x)ᴴ * ketMatrix x
  have hu : 0 ≤ U := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose _)
  have hv : 0 ≤ V := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have pu := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg U)
  have pv := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
  have he : (CFC.sqrt U ⊗ₖ CFC.sqrt V) * (CFC.sqrt U ⊗ₖ CFC.sqrt V) =
      partialTranspose (vecMulVec x (star x)) * partialTranspose (vecMulVec x (star x)) := by
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self U hu,
      CFC.sqrt_mul_sqrt_self V hv, pure_partialTranspose_sq]
  rw [cfc_abs_eq_of_posSemidef_sq (partialTranspose_isHermitian
    (posSemidef_vecMulVec_self_star x).isHermitian) (pu.kronecker pv) he]
  exact pu.kronecker pv.transpose

/-- A `2 × 2` complex Hermitian matrix with nonnegative trace and determinant is PSD. -/
theorem posSemidef_fin_two_of_trace_det {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.IsHermitian) (ht : 0 ≤ A.trace) (hd : 0 ≤ A.det) : A.PosSemidef := by
  rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at ht
  rw [h.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hd
  change 0 ≤ (h.eigenvalues 0 : ℂ) + (h.eigenvalues 1 : ℂ) at ht
  change 0 ≤ (h.eigenvalues 0 : ℂ) * (h.eigenvalues 1 : ℂ) at hd
  rw [← Complex.ofReal_add] at ht
  rw [← Complex.ofReal_mul] at hd
  have tr : 0 ≤ h.eigenvalues 0 + h.eigenvalues 1 := (Complex.nonneg_iff.mp ht).1
  have de : 0 ≤ h.eigenvalues 0 * h.eigenvalues 1 := (Complex.nonneg_iff.mp hd).1
  rw [h.posSemidef_iff_eigenvalues_nonneg]
  intro i
  fin_cases i
  · change 0 ≤ h.eigenvalues 0
    by_contra! he
    exact (not_lt_of_ge de) (mul_neg_of_neg_of_pos he (by linarith))
  · change 0 ≤ h.eigenvalues 1
    by_contra! he
    exact (not_lt_of_ge de) (mul_neg_of_pos_of_neg (by linarith) he)

/-- A `2 × 2` complex Hermitian matrix with positive trace and positive determinant is PosDef. -/
theorem posDef_fin_two_of_trace_det {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.IsHermitian) (ht : 0 < A.trace) (hd : 0 < A.det) : A.PosDef := by
  rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at ht
  rw [h.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hd
  change 0 < (h.eigenvalues 0 : ℂ) + (h.eigenvalues 1 : ℂ) at ht
  change 0 < (h.eigenvalues 0 : ℂ) * (h.eigenvalues 1 : ℂ) at hd
  rw [← Complex.ofReal_add] at ht
  rw [← Complex.ofReal_mul] at hd
  have tr : 0 < h.eigenvalues 0 + h.eigenvalues 1 := (Complex.pos_iff.mp ht).1
  have de : 0 < h.eigenvalues 0 * h.eigenvalues 1 := (Complex.pos_iff.mp hd).1
  rw [h.posDef_iff_eigenvalues_pos]
  intro i
  fin_cases i
  · change 0 < h.eigenvalues 0
    by_contra! he
    have h1 : 0 < h.eigenvalues 1 := by linarith
    exact not_le_of_gt de (mul_nonpos_of_nonpos_of_nonneg he h1.le)
  · change 0 < h.eigenvalues 1
    by_contra! he
    have h0 : 0 < h.eigenvalues 0 := by linarith
    exact not_le_of_gt de (mul_nonpos_of_nonneg_of_nonpos h0.le he)

/-- Full-rank signed SVD for nonsingular `2 × 2` complex matrices. -/
theorem signedSVD_fin_two (X : Matrix (Fin 2) (Fin 2) ℂ) (hx : X.det ≠ 0) :
    ∃ (U W : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ),
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ 0 < a ∧ 0 < b ∧
      Uᴴ * X * W = diagonal ![(a : ℂ), -(b : ℂ)] := by
  have hp := posSemidef_conjTranspose_mul_self X
  let h := hp.isHermitian
  let W : Matrix (Fin 2) (Fin 2) ℂ := h.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := h.eigenvectorUnitary.property.1
  have ht : Wᴴ * (Xᴴ * X) * W = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at he
    exact he
  have hd : (Wᴴ * (Xᴴ * X) * W).det ≠ 0 := by
    rw [det_mul, det_mul, det_mul, det_conjTranspose, det_conjTranspose]
    have hwd := Matrix.det_ne_zero_of_left_inverse hw
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hwd) (mul_ne_zero (star_ne_zero.mpr hx) hx)) hwd
  rw [ht, Matrix.det_diagonal, Fin.prod_univ_two] at hd
  have h0 : 0 < h.eigenvalues 0 := lt_of_le_of_ne (hp.eigenvalues_nonneg 0) (by
    intro he; apply hd; rw [← he, Complex.ofReal_zero, zero_mul])
  have h1 : 0 < h.eigenvalues 1 := lt_of_le_of_ne (hp.eigenvalues_nonneg 1) (by
    intro he; apply hd; rw [← he, Complex.ofReal_zero, mul_zero])
  let a := Real.sqrt (h.eigenvalues 0)
  let b := Real.sqrt (h.eigenvalues 1)
  have ha : 0 < a := Real.sqrt_pos.mpr h0
  have hb : 0 < b := Real.sqrt_pos.mpr h1
  let d : Fin 2 → ℂ := ![(a : ℂ), -(b : ℂ)]
  let D := diagonal d
  let G := diagonal (fun i => (d i)⁻¹)
  have hGD : G * D = 1 := by
    unfold G D
    rw [diagonal_mul_diagonal, ← diagonal_one (n := Fin 2)]
    congr 1; funext i; apply inv_mul_cancel₀
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr ha.ne'
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb.ne')
  have hG : Gᴴ = G := by
    rw [show G = diagonal (fun i => (d i)⁻¹) from rfl, diagonal_conjTranspose]
    congr 1; funext i; fin_cases i <;> simp [d]
  have hD : Wᴴ * (Xᴴ * X) * W = D * D := by
    rw [ht, show D = diagonal d from rfl, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i
    · change (h.eigenvalues 0 : ℂ) = (a : ℂ) * a
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
    · change (h.eigenvalues 1 : ℂ) = -(b : ℂ) * -b
      rw [neg_mul_neg, ← Complex.ofReal_mul, Real.mul_self_sqrt h1.le]
  let U := X * W * G
  have hU : Uᴴ * X * W = D := by
    unfold U
    rw [conjTranspose_mul, conjTranspose_mul, hG]
    calc
      _ = G * (Wᴴ * (Xᴴ * X) * W) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hD, ← Matrix.mul_assoc, hGD, Matrix.one_mul]
  exact ⟨U, W, a, b, by rw [show Uᴴ * U = Uᴴ * (X * W * G) from rfl, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hU, mul_eq_one_comm.mp hGD], hw, ha, hb, hU⟩

end NousLib.BipartitePartialTranspose
