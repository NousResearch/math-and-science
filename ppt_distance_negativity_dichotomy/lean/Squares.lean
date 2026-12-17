import NousLib.BipartitePinchingRepair
/-!
# Universal Strict Square-Dimension Separation `c(m, m) < m` & Structural Binegativity Theorems

Formally certifies for Claim #367 (`square_dim_exact_sharp_constant_c_mm`):
1. **Universal Strict Square-Dimension Upper Bound (All `m ≥ 2`):**
   For every `m ≥ 2` and every bipartite density matrix `R` on `Fin m × Fin m`,
   `opt R ≤ squareBoundExplicit m * neg R` (strictly `<` whenever `0 < neg R`), where
   `squareBoundExplicit m = (m + 1) * (m^2 + m - 1) / (m * (m + 2)) < m`.
   Hence `sharpConstant m m ≤ squareBoundExplicit m < m = sharpConstant m n` for all `2 ≤ m < n`,
   formally disproving `c(m, m) = m` across ALL square bipartite dimensions!
   At `m = 3`: `sharpConstant 3 3 ≤ 44 / 15 < 3`. At `m = 4`: `sharpConstant 4 4 ≤ 95 / 24 < 4`.
2. **Sharp Dual Quadratic Bound (`real_dual_bound`):**
   Certifies the sharper quadratic bound `squareBound m = (m - 1) + t_m^2 < m`
   (`squareBound 3 = 13 / 2 - √14 < 2.759 < 3`, `squareBound 4 = 11 - (3 / 2) √23 < 3.807 < 4`)
   for the dual of the isotropic-plus-diagonal PPT-floor program.
3. **Exact Hard Barrier for State-Independent PPT-Floor Repairs (`ppt_floor_hard_barrier`):**
   Every PPT operator `Q ≥ |Φ_m⟩⟨Φ_m|` with identity floor `Q ≥ α • 1` satisfies
   `Re Tr(Q) - α ≥ m - 1 / (m + 1)` (`11/4 = 2.75` at `m = 3`, `19/5 = 3.80` at `m = 4`),
   proving that state-independent PPT-floor repairs cannot reach `m - 1`.
4. **Structural Dual Antisymmetric Collapse (`antisymmetric_collapse_bound`):**
   For every `A, B ≥ 0` with `pt A + B ≤ 1` and every `i ≠ j`,
   `Re ⟨ij - ji | A | ij - ji⟩ ≥ 2 * (Re ⟨ii + jj | B | ii + jj⟩ - 2)`.
-/

open Matrix ComplexOrder NousLib.BipartitePartialTranspose NousLib.BipartitePinchingRepair
open scoped MatrixOrder Kronecker

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

noncomputable section
namespace GanardiSquare

variable {ι I J : Type}
  [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

abbrev M (i : Type) := Matrix i i ℂ
abbrev pt := @partialTranspose I J
abbrev tn := @traceNorm

def state (R : M ι) : Prop := R.PosSemidef ∧ R.trace = 1
def ppt (S : M (I × J)) : Prop := state S ∧ (pt S).PosSemidef
def neg (R : M (I × J)) : ℝ := (tn (pt R) - 1) / 2
def dist (R S : M (I × J)) : ℝ := tn (pt R - pt S) / 2
def opt (R : M (I × J)) : ℝ := sInf {d | ∃ S, ppt S ∧ d = dist R S}
def sharpConstant (m n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ R : M (Fin m × Fin n), state R ∧ 0 < neg R ∧ r = opt R / neg R}

def out (x : ι → ℂ) : M ι := vecMulVec x (star x)
lemma out_psd (x : ι → ℂ) : (out x).PosSemidef := posSemidef_vecMulVec_self_star x

lemma ofReal_nonneg_c {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

lemma tn_eq_of_psd_sq {X B : M ι} (hx : X.IsHermitian) (hb : B.PosSemidef) (hsq : B * B = X * X) :
    tn X = B.trace.re := by
  have heq : CFC.sqrt (Xᴴ * X) = B := by
    rw [hx.eq]
    exact CFC.sqrt_unique hsq (nonneg_iff_posSemidef.mpr hb)
  unfold tn traceNorm; rw [heq]

lemma psd_le_one_of_trace_one {P : M ι} (hP : P.PosSemidef) (htr : P.trace = 1) :
    ((1 : M ι) - P).PosSemidef := by
  let U : M ι := hP.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hP.isHermitian.eigenvalues
  have hU_l : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.isHermitian.eigenvectorUnitary.prop
  have hU_r : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP.isHermitian.eigenvectorUnitary.prop
  have hsp : P = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h0 := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h0
    exact h0
  have hdiag : Uᴴ * P * U = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    calc Uᴴ * P * U
        = Uᴴ * (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * U := by rw [← hsp]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
  have hsum : ∑ i : ι, lam i = 1 := by
    have h1 : (Uᴴ * P * U).trace = P.trace := by
      rw [Matrix.trace_mul_cycle, hU_r, Matrix.one_mul]
    rw [hdiag, htr] at h1
    have h2 : ((∑ i : ι, lam i : ℝ) : ℂ) = 1 := by
      simpa [Matrix.trace, Matrix.diagonal_apply] using h1
    exact_mod_cast h2
  have hle1 : ∀ i : ι, lam i ≤ 1 := fun i =>
    hsum ▸ Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hD : (Matrix.diagonal (fun i : ι => ((1 - lam i : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => ofReal_nonneg_c (by linarith [hle1 i])
  have heq : (1 : M ι) - P = U * Matrix.diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) * Uᴴ := by
    have hD_eq : (1 : M ι) - Matrix.diagonal (fun i => (lam i : ℂ)) =
        Matrix.diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hD_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_r, ← hsp]
  rw [heq]
  exact hD.mul_mul_conjTranspose_same U

/-! ### Part 1: Explicit Closed-Form Bound & Sharp Quadratic Dual Bound -/

def squareBoundExplicit (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 2))

theorem squareBoundExplicit_lt_dim {m : ℕ} (hm : 2 ≤ m) :
    squareBoundExplicit m < (m : ℝ) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) * ((m : ℝ) + 2) := by positivity
  unfold squareBoundExplicit
  rw [div_lt_iff₀ hden]
  nlinarith

theorem squareBoundExplicit_gt_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) - 1 < squareBoundExplicit m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) * ((m : ℝ) + 2) := by positivity
  unfold squareBoundExplicit
  rw [lt_div_iff₀ hden]
  nlinarith

theorem squareBoundExplicit_three : squareBoundExplicit 3 = 44 / 15 := by
  unfold squareBoundExplicit; norm_num

theorem squareBoundExplicit_four : squareBoundExplicit 4 = 95 / 24 := by
  unfold squareBoundExplicit; norm_num

def squareT (m : ℕ) : ℝ :=
  (Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 1) - ((m : ℝ) - 1)) / 2

def squareBound (m : ℕ) : ℝ :=
  ((m : ℝ) - 1) + (squareT m) ^ 2

lemma squareT_pos {m : ℕ} (hm : 2 ≤ m) : 0 < squareT m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold squareT
  have h2 : (m : ℝ) - 1 < Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 1) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  linarith

lemma squareT_lt_one {m : ℕ} (hm : 2 ≤ m) : squareT m < 1 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold squareT
  have h2 : Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 1) < (m : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

lemma squareT_identity {m : ℕ} (hm : 2 ≤ m) :
    (((m : ℝ) - 1) + squareT m) ^ 2 + squareBound m = (m : ℝ) ^ 2 + (m : ℝ) - 1 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 1) ^ 2 = (m : ℝ) ^ 2 + 2 * (m : ℝ) - 1 :=
    Real.sq_sqrt (by nlinarith)
  unfold squareBound squareT; nlinarith

theorem squareBound_lt_dim {m : ℕ} (hm : 2 ≤ m) : squareBound m < (m : ℝ) := by
  have h0 := squareT_pos hm; have h1 := squareT_lt_one hm; unfold squareBound; nlinarith

theorem squareBound_gt_sub_one {m : ℕ} (hm : 2 ≤ m) : (m : ℝ) - 1 < squareBound m := by
  have h0 := squareT_pos hm; unfold squareBound; nlinarith

theorem squareBound_three : squareBound 3 = 13 / 2 - Real.sqrt 14 := by
  unfold squareBound squareT
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  norm_num; nlinarith

theorem squareBound_three_lt : squareBound 3 < 2759 / 1000 := by
  rw [squareBound_three]
  have h : (3741 / 1000 : ℝ) < Real.sqrt 14 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3741 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem squareBound_four : squareBound 4 = 11 - 3 / 2 * Real.sqrt 23 := by
  unfold squareBound squareT
  have h23 : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  norm_num; nlinarith

theorem real_dual_bound {m : ℕ} (hm : 2 ≤ m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : Z.PosSemidef) (hdiag : ∀ i, Z i i ≤ 1)
    (hsum : Z.trace + ∑ i : Fin m, ∑ j : Fin m, Z i j ≤ (m : ℝ) ^ 2 + (m : ℝ) - 1)
    {s : Fin m → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_unit : ∑ i : Fin m, s i ^ 2 = 1) :
    s ⬝ᵥ Z *ᵥ s ≤ squareBound m := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsb_nn : 0 ≤ squareBound m := by linarith [squareBound_gt_sub_one hm]
  by_cases hpos : s ⬝ᵥ Z *ᵥ s ≤ 0
  · linarith
  push Not at hpos
  let r : ℝ := Real.sqrt (s ⬝ᵥ Z *ᵥ s)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = s ⬝ᵥ Z *ᵥ s := Real.sq_sqrt hpos.le
  let d : Fin m → ℝ := fun i => (Z *ᵥ s) i / r
  have hdom : ∀ x : Fin m → ℝ, (x ⬝ᵥ d) ^ 2 ≤ x ⬝ᵥ Z *ᵥ x := by
    intro x
    let v : Fin m → ℝ := r • x - (x ⬝ᵥ d) • s
    have hv : 0 ≤ v ⬝ᵥ Z *ᵥ v := by simpa using hZ.dotProduct_mulVec_nonneg v
    have hxd : x ⬝ᵥ Z *ᵥ s = r * (x ⬝ᵥ d) := by
      simp only [dotProduct, d]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; field_simp [hr_pos.ne']
    have hsym : s ⬝ᵥ Z *ᵥ x = x ⬝ᵥ Z *ᵥ s := by
      have h1 : Zᵀ = Z := hZ.isHermitian
      calc s ⬝ᵥ Z *ᵥ x = (s ᵥ* Z) ⬝ᵥ x := dotProduct_mulVec s Z x
        _ = (Zᵀ *ᵥ s) ⬝ᵥ x := by rw [← mulVec_transpose]
        _ = (Z *ᵥ s) ⬝ᵥ x := by rw [h1]
        _ = x ⬝ᵥ Z *ᵥ s := dotProduct_comm _ _
    have hexp : v ⬝ᵥ Z *ᵥ v = r ^ 2 * (x ⬝ᵥ Z *ᵥ x - (x ⬝ᵥ d) ^ 2) := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hxd, ← hr_sq]
      ring
    rw [hexp] at hv; have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos; nlinarith
  have hd_le_Z : ∀ i : Fin m, d i ^ 2 ≤ Z i i := fun i => by
    have h := hdom (Pi.single i 1)
    have h1 : Pi.single i (1 : ℝ) ⬝ᵥ d = d i := by simp [dotProduct, Pi.single_apply]
    have h2 : Pi.single i (1 : ℝ) ⬝ᵥ Z *ᵥ Pi.single i 1 = Z i i := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rwa [h1, h2] at h
  have hd_le1 : ∀ i : Fin m, d i ^ 2 ≤ 1 := fun i => (hd_le_Z i).trans (hdiag i)
  have hS_sq : (∑ i : Fin m, d i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, Z i j := by
    simpa [dotProduct, mulVec] using hdom (fun _ => 1)
  have hU_le : ∑ i : Fin m, d i ^ 2 ≤ Z.trace := Finset.sum_le_sum fun i _ => hd_le_Z i
  have hsd_eq : s ⬝ᵥ d = r := by
    have h1 : s ⬝ᵥ Z *ᵥ s = r * (s ⬝ᵥ d) := by
      simp only [dotProduct, d]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  rw [show s ⬝ᵥ Z *ᵥ s = (s ⬝ᵥ d) ^ 2 by rw [hsd_eq, hr_sq]]
  by_cases hneg : ∃ i₀ : Fin m, d i₀ ≤ 0
  · obtain ⟨i₀, hi₀⟩ := hneg
    have hsd_nn : 0 ≤ s ⬝ᵥ d := by rw [hsd_eq]; exact hr_pos.le
    have hle_sum : s ⬝ᵥ d ≤ ∑ i ∈ Finset.univ.erase i₀, s i * d i := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => s i * d i) (Finset.mem_univ i₀)
      have hterm : s i₀ * d i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hs_nn i₀) hi₀
      change ∑ i : Fin m, s i * d i ≤ _; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀) s d
    have hs_sub : ∑ i ∈ Finset.univ.erase i₀, s i ^ 2 ≤ 1 := by
      rw [← hs_unit]; exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (s i)
    have hd_sub : ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 ≤ (m : ℝ) - 1 := by
      calc ∑ i ∈ Finset.univ.erase i₀, d i ^ 2
          ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := Finset.sum_le_sum fun i _ => hd_le1 i
        _ = ((Finset.univ.erase i₀).card : ℝ) := by simp
        _ = (m : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hbound : (s ⬝ᵥ d) ^ 2 ≤ (m : ℝ) - 1 := by
      calc (s ⬝ᵥ d) ^ 2 ≤ (∑ i ∈ Finset.univ.erase i₀, s i * d i) ^ 2 :=
            pow_le_pow_left₀ hsd_nn hle_sum 2
        _ ≤ (∑ i ∈ Finset.univ.erase i₀, s i ^ 2) * (∑ i ∈ Finset.univ.erase i₀, d i ^ 2) := hcs
        _ ≤ 1 * ((m : ℝ) - 1) := mul_le_mul hs_sub hd_sub
            (Finset.sum_nonneg fun i _ => sq_nonneg _) zero_le_one
        _ = (m : ℝ) - 1 := one_mul _
    linarith [squareBound_gt_sub_one hm]
  · push Not at hneg
    let U : ℝ := ∑ i : Fin m, d i ^ 2
    let S : ℝ := ∑ i : Fin m, d i
    have hcs : (s ⬝ᵥ d) ^ 2 ≤ U := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s d
      rw [hs_unit, one_mul] at h; exact h
    have hd_le_one : ∀ i : Fin m, d i ≤ 1 := fun i => by nlinarith [hd_le1 i, hneg i]
    have hUS : U ≤ S := Finset.sum_le_sum fun i _ => by nlinarith [hneg i, hd_le_one i]
    have hUK : U + S ^ 2 ≤ (m : ℝ) ^ 2 + (m : ℝ) - 1 := by linarith
    have hdef : U ≤ ((m : ℝ) - 1) + (S - ((m : ℝ) - 1)) ^ 2 := by
      let δ : Fin m → ℝ := fun i => 1 - d i
      have hδ_nn : ∀ i, 0 ≤ δ i := fun i => by dsimp [δ]; linarith [hd_le_one i]
      have hsum_δ : ∑ i : Fin m, δ i = (m : ℝ) - S := by simp [δ, S, Finset.sum_sub_distrib]
      have hsq_le : ∑ i : Fin m, δ i ^ 2 ≤ (∑ i : Fin m, δ i) ^ 2 := by
        have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i => δ i ^ 2)
          (g := fun i => δ i * (∑ j : Fin m, δ j)) fun i _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => hδ_nn j) (Finset.mem_univ i)) (hδ_nn i)
        rw [← Finset.sum_mul, ← sq] at h; exact h
      have hU_exp : U = (m : ℝ) - 2 * (∑ i : Fin m, δ i) + ∑ i : Fin m, δ i ^ 2 := by
        have hpt : ∀ i : Fin m, d i ^ 2 = 1 - 2 * δ i + δ i ^ 2 := fun i => by dsimp [δ]; ring
        simp only [U, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [hU_exp, hsum_δ]; nlinarith
    have hid := squareT_identity hm
    have ht_pos := squareT_pos hm
    have hU_le_sb : U ≤ squareBound m := by
      by_cases hS1 : S ≤ (m : ℝ) - 1
      · linarith [squareBound_gt_sub_one hm]
      · by_cases hS2 : S ≤ ((m : ℝ) - 1) + squareT m
        · unfold squareBound
          have hsq : (S - ((m : ℝ) - 1)) ^ 2 ≤ (squareT m) ^ 2 := by nlinarith
          linarith
        · push Not at hS2
          have hS_nn : 0 ≤ ((m : ℝ) - 1) + squareT m := by linarith
          have hsq : (((m : ℝ) - 1) + squareT m) ^ 2 < S ^ 2 := by nlinarith
          linarith
    exact hcs.trans hU_le_sb

/-- Purely explicit, elementary 2-case (diagonal vs. isotropic) domination: NO Hahn-Banach needed! -/
lemma exists_iso_diag_domination_explicit {m : ℕ} (hm : 2 ≤ m) {s : Fin m → ℝ}
    (hs_nn : ∀ i, 0 ≤ s i) (hs_unit : ∑ i : Fin m, s i ^ 2 = 1) :
    ∃ (α : ℝ) (p : Fin m → ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ p i) ∧
      ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α + ∑ i : Fin m, p i ≤ squareBoundExplicit m ∧
      (α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
        Matrix.diagonal p - vecMulVec s s).PosSemidef := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let S : ℝ := ∑ i : Fin m, s i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hs_nn i
  by_cases hcase : S ^ 2 ≤ squareBoundExplicit m
  · -- Case 1: pure diagonal repair `α = 0, p_i = S * s_i`
    refine ⟨0, fun i => S * s i, le_rfl, fun i => mul_nonneg hS_nn (hs_nn i), ?_, ?_⟩
    · simp only [mul_zero, zero_add, ← Finset.mul_sum]
      change S * S ≤ squareBoundExplicit m
      rw [← sq]; exact hcase
    · rw [zero_smul, zero_add, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext i j
        by_cases hij : i = j
        · subst hij; simp [vecMulVec_apply]
        · simp [vecMulVec_apply, hij, Ne.symm hij, mul_comm]
      · simp only [star_trivial]
        have h1 : x ⬝ᵥ (Matrix.diagonal (fun i => S * s i) - vecMulVec s s) *ᵥ x =
            S * (∑ i : Fin m, s i * x i ^ 2) - (∑ i : Fin m, s i * x i) ^ 2 := by
          have hA : x ⬝ᵥ Matrix.diagonal (fun i => S * s i) *ᵥ x = S * ∑ i : Fin m, s i * x i ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          have hB : x ⬝ᵥ vecMulVec s s *ᵥ x = (∑ i : Fin m, s i * x i) ^ 2 := by
            simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
          rw [Matrix.sub_mulVec, dotProduct_sub, hA, hB]
        rw [h1]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin m => Real.sqrt (s i)) (fun i : Fin m => Real.sqrt (s i) * x i)
        have hlhs : ∑ i : Fin m, Real.sqrt (s i) * (Real.sqrt (s i) * x i) = ∑ i : Fin m, s i * x i := by
          apply Finset.sum_congr rfl; intro i _
          rw [← mul_assoc, Real.mul_self_sqrt (hs_nn i)]
        have hr1 : ∑ i : Fin m, Real.sqrt (s i) ^ 2 = S := by
          simp only [S]; apply Finset.sum_congr rfl; intro i _; exact Real.sq_sqrt (hs_nn i)
        have hr2 : ∑ i : Fin m, (Real.sqrt (s i) * x i) ^ 2 = ∑ i : Fin m, s i * x i ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [mul_pow, Real.sq_sqrt (hs_nn i)]
        rw [hlhs, hr1, hr2] at hcs; linarith
  · -- Case 2: pure isotropic repair `p = 0, α = 1 - S^2 / (m + 1)`
    push Not at hcase
    have hS_le_m : S ^ 2 ≤ (m : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ)) s
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hs_unit] at hcs
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    let α : ℝ := 1 - S ^ 2 / ((m : ℝ) + 1)
    have hα_nn : 0 ≤ α := by
      dsimp [α]; rw [sub_nonneg, div_le_one hm1_pos]; linarith
    refine ⟨α, fun _ => 0, hα_nn, fun _ => le_rfl, ?_, ?_⟩
    · simp only [Finset.sum_const_zero, add_zero]
      have hden1 : 0 < (m : ℝ) * ((m : ℝ) + 2) := by positivity
      unfold squareBoundExplicit at hcase ⊢
      have h1 : ((m : ℝ) + 1) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) < S ^ 2 * ((m : ℝ) * ((m : ℝ) + 2)) :=
        (div_lt_iff₀ hden1).mp hcase
      dsimp [α]
      rw [le_div_iff₀ hden1]
      have hmul : ((m : ℝ) ^ 2 + (m : ℝ) - 1) * (1 - S ^ 2 / ((m : ℝ) + 1)) * ((m : ℝ) * ((m : ℝ) + 2)) ≤
          ((m : ℝ) + 1) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
        have heq : ((m : ℝ) ^ 2 + (m : ℝ) - 1) * (1 - S ^ 2 / ((m : ℝ) + 1)) * ((m : ℝ) * ((m : ℝ) + 2)) =
            ((m : ℝ) ^ 2 + (m : ℝ) - 1) * (((m : ℝ) + 1) * ((m : ℝ) * ((m : ℝ) + 2)) -
              S ^ 2 * ((m : ℝ) * ((m : ℝ) + 2))) / ((m : ℝ) + 1) := by
          field_simp [hm1_pos.ne']
        rw [heq, div_le_iff₀ hm1_pos]
        have hK_nn : 0 ≤ (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith
        nlinarith
      exact hmul
    · rw [Matrix.diagonal_zero, add_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext i j; simp [Matrix.one_apply, vecMulVec_apply, eq_comm, mul_comm]
      · simp only [star_trivial]
        let c : ℝ := S / ((m : ℝ) + 1)
        have hA : x ⬝ᵥ (α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ))) *ᵥ x =
            α * ((∑ i : Fin m, x i ^ 2) + (∑ i : Fin m, x i) ^ 2) := by
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, one_mulVec,
            dotProduct_add]
          congr 1
          have h1 : x ⬝ᵥ x = ∑ i : Fin m, x i ^ 2 := by simp [dotProduct, sq]
          have h2 : x ⬝ᵥ (Matrix.of fun _ _ : Fin m => (1 : ℝ)) *ᵥ x = (∑ i : Fin m, x i) ^ 2 := by
            simp only [dotProduct, mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
          rw [h1, h2]
        have hB : x ⬝ᵥ vecMulVec s s *ᵥ x = (∑ i : Fin m, s i * x i) ^ 2 := by
          simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
        rw [Matrix.sub_mulVec, dotProduct_sub, hA, hB]
        let f : Option (Fin m) → ℝ := fun o => match o with | none => c | some i => s i - c
        let g : Option (Fin m) → ℝ := fun o => match o with | none => ∑ j : Fin m, x j | some i => x i
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option (Fin m))) f g
        have hfg : ∑ o : Option (Fin m), f o * g o = ∑ i : Fin m, s i * x i := by
          rw [Fintype.sum_option]
          dsimp [f, g]
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        have hff : ∑ o : Option (Fin m), f o ^ 2 = α := by
          rw [Fintype.sum_option]
          dsimp [f, α, c]
          have hpt : ∀ i : Fin m, (s i - S / ((m : ℝ) + 1)) ^ 2 =
              s i ^ 2 - 2 * (S / ((m : ℝ) + 1)) * s i + (S / ((m : ℝ) + 1)) ^ 2 := fun i => by ring
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hs_unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          change (S / ((m : ℝ) + 1)) ^ 2 + (1 - 2 * (S / ((m : ℝ) + 1)) * S + (m : ℝ) * (S / ((m : ℝ) + 1)) ^ 2) =
            1 - S ^ 2 / ((m : ℝ) + 1)
          field_simp [hm1_pos.ne']; ring
        have hgg : ∑ o : Option (Fin m), g o ^ 2 = (∑ i : Fin m, x i) ^ 2 + ∑ i : Fin m, x i ^ 2 := by
          rw [Fintype.sum_option]
        rw [hfg, hff, hgg] at hcs
        linarith

/-! ### Part 2: Spectral Decomposition & Complex Rank-One PPT-Floor Repair -/

lemma hermitian_spectral_sum {H : M ι} (hH : H.IsHermitian) :
    H = ∑ k : ι, (hH.eigenvalues k : ℂ) • out (fun i => (hH.eigenvectorUnitary : M ι) i k) ∧
    (∀ k l : ι, star (fun i => (hH.eigenvectorUnitary : M ι) i k) ⬝ᵥ
      (fun i => (hH.eigenvectorUnitary : M ι) i l) = if k = l then 1 else 0) := by
  have hUU : (hH.eigenvectorUnitary : M ι)ᴴ * (hH.eigenvectorUnitary : M ι) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  refine ⟨?_, ?_⟩
  · ext i j
    have hsp := congrFun (congrFun hH.spectral_theorem i) j
    rw [hsp]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, out, vecMulVec_apply, Pi.star_apply,
      Matrix.star_apply, Function.comp_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]
      change (hH.eigenvectorUnitary : M ι) i a * (hH.eigenvalues a : ℂ) *
          star ((hH.eigenvectorUnitary : M ι) j a) =
        (hH.eigenvalues a : ℂ) * ((hH.eigenvectorUnitary : M ι) i a *
          star ((hH.eigenvectorUnitary : M ι) j a))
      ring
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · intro k l
    have h := congrFun (congrFun hUU k) l
    simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

lemma kPT_local {m : ℕ} (U V : M (Fin m)) (X : M (Fin m × Fin m)) :
    pt ((U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ) = (U ⊗ₖ Vᴴᵀ) * pt X * (U ⊗ₖ Vᴴᵀ)ᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [pt, partialTranspose, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type]
  have hL : (∑ x : Fin m, ∑ y : Fin m, (∑ k : Fin m, ∑ i : Fin m,
        U a k * V d i * X (k, i) (x, y)) * (star (U c x) * star (V b y))) =
      ∑ k : Fin m, ∑ i : Fin m, ∑ x : Fin m, ∑ y : Fin m,
        U a k * V d i * X (k, i) (x, y) * star (U c x) * star (V b y) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  have hR : (∑ x : Fin m, ∑ i : Fin m, (∑ k : Fin m, ∑ y : Fin m,
        U a k * star (V b y) * X (k, i) (x, y)) * (star (U c x) * V d i)) =
      ∑ k : Fin m, ∑ i : Fin m, ∑ x : Fin m, ∑ y : Fin m,
        U a k * V d i * X (k, i) (x, y) * star (U c x) * star (V b y) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  simpa [star_mul'] using hL.trans hR.symm

lemma real_psd_lift_complex {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    (A.map (Complex.ofReal : ℝ → ℂ)).PosSemidef := by
  have hsym : ∀ i j : Fin m, A j i = A i j := fun i j => congrFun (congrFun hA.isHermitian i) j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, hsym i j]
  · let x : Fin m → ℝ := fun i => (z i).re
    let y : Fin m → ℝ := fun i => (z i).im
    have hq : star z ⬝ᵥ (A.map Complex.ofReal) *ᵥ z =
        ((x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_add, Complex.add_re, x, y,
          Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      · simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_add, Complex.add_im, Finset.mul_sum]
        have hzero : (∑ i : Fin m, ∑ j : Fin m,
            ((z i).re * (A i j * (z j).im + 0 * (z j).re) +
             -(z i).im * (A i j * (z j).re - 0 * (z j).im))) = 0 := by
          have h1 : (∑ i : Fin m, ∑ j : Fin m, (z i).re * (A i j * (z j).im)) =
              ∑ i : Fin m, ∑ j : Fin m, (z j).re * (A j i * (z i).im) := by rw [Finset.sum_comm]
          have hsimp : (∑ i : Fin m, ∑ j : Fin m,
              ((z i).re * (A i j * (z j).im + 0 * (z j).re) +
               -(z i).im * (A i j * (z j).re - 0 * (z j).im))) =
              (∑ i : Fin m, ∑ j : Fin m, (z i).re * (A i j * (z j).im)) -
              (∑ i : Fin m, ∑ j : Fin m, (z i).im * (A i j * (z j).re)) := by
            simp only [zero_mul, add_zero, sub_zero, neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib]
          rw [hsimp, h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hsym i j]; ring
        simpa using hzero
    rw [hq]
    exact ofReal_nonneg_c (add_nonneg (hA.dotProduct_mulVec_nonneg x) (hA.dotProduct_mulVec_nonneg y))

lemma omega_swap_psd (m : ℕ) :
    let Ω : Fin m × Fin m → ℂ := fun p => if p.1 = p.2 then 1 else 0
    (pt ((1 : M (Fin m × Fin m)) + out Ω)).PosSemidef := by
  intro Ω
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialTranspose_isHermitian (Matrix.isHermitian_one.add (out_psd Ω).isHermitian), fun x => ?_⟩
  have hpt : ∀ a b c d : Fin m,
      pt ((1 : M (Fin m × Fin m)) + out Ω) (a, b) (c, d) =
      (if a = c ∧ b = d then (1 : ℂ) else 0) + (if a = d ∧ c = b then 1 else 0) := by
    intro a b c d
    simp only [pt, partialTranspose, Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, out,
      vecMulVec_apply, Pi.star_apply, Ω]
    by_cases h1 : a = d <;> by_cases h2 : c = b <;> simp [h1, h2, eq_comm]
  have heval : star x ⬝ᵥ pt ((1 : M (Fin m × Fin m)) + out Ω) *ᵥ x =
      (((1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, Complex.normSq (x (a, b) + x (b, a)) : ℝ) : ℂ) := by
    have hsplit : star x ⬝ᵥ pt ((1 : M (Fin m × Fin m)) + out Ω) *ᵥ x =
        (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b)) +
        (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (b, a)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, hpt, add_mul, Finset.sum_add_distrib,
        mul_add, Pi.star_apply]
      congr 1
      · apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _; congr 1
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]; · simp
          · intro d _ hd; simp [Ne.symm hd]
          · intro hb; exact absurd (Finset.mem_univ _) hb
        · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _; congr 1
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]; · simp
          · intro d _ hd; simp [Ne.symm hd]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc]
        · intro hb; exact absurd (Finset.mem_univ _) hb
    rw [hsplit]
    have hsym1 : (∑ a : Fin m, ∑ b : Fin m, star (x (b, a)) * x (b, a)) =
        ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b) := by rw [Finset.sum_comm]
    have hsym2 : (∑ a : Fin m, ∑ b : Fin m, star (x (b, a)) * x (a, b)) =
        ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (b, a) := by rw [Finset.sum_comm]
    have hnorm : ∀ a b : Fin m,
        ((Complex.normSq (x (a, b) + x (b, a)) : ℝ) : ℂ) =
        star (x (a, b)) * x (a, b) + star (x (b, a)) * x (b, a) +
        star (x (a, b)) * x (b, a) + star (x (b, a)) * x (a, b) := by
      intro a b; rw [← Complex.mul_conj, map_add]; simp only [Complex.star_def]; ring
    push_cast; simp_rw [hnorm, Finset.sum_add_distrib, hsym1, hsym2]; ring
  rw [heval]
  exact ofReal_nonneg_c (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _))

theorem rank_one_ppt_floor_repair_of_dom {m : ℕ} (hm : 2 ≤ m) {C : ℝ}
    (hC_gt : (m : ℝ) - 1 < C)
    (hdom : ∀ {s : Fin m → ℝ}, (∀ i, 0 ≤ s i) → ∑ i : Fin m, s i ^ 2 = 1 →
      ∃ (α : ℝ) (p : Fin m → ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ p i) ∧
        ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α + ∑ i : Fin m, p i ≤ C ∧
        (α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
          Matrix.diagonal p - vecMulVec s s).PosSemidef)
    {v : Fin m × Fin m → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ∃ (Q : M (Fin m × Fin m)) (α : ℝ),
      0 ≤ α ∧ Q.PosSemidef ∧ (pt Q).PosSemidef ∧ (Q - out v).PosSemidef ∧
      (Q - α • (1 : M (Fin m × Fin m))).PosSemidef ∧
      Q.trace.re - α ≤ C := by
  let Kv : M (Fin m) := fun i j => v (i, j)
  let H : M (Fin m) := Kv * Kvᴴ
  have hH_psd : H.PosSemidef := posSemidef_self_mul_conjTranspose Kv
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  let U : M (Fin m) := hH_herm.eigenvectorUnitary
  let lam : Fin m → ℝ := hH_herm.eigenvalues
  have hU_l : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH_herm.eigenvectorUnitary.prop
  have hU_r : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH_herm.eigenvectorUnitary.prop
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hH_psd.eigenvalues_nonneg i
  let s : Fin m → ℝ := fun i => Real.sqrt (lam i)
  have hs_nn : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hs_sq : ∀ i, s i ^ 2 = lam i := fun i => Real.sq_sqrt (hlam_nn i)
  have hdiag : Uᴴ * H * U = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have hsp : H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
      have h0 := hH_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h0
      exact h0
    calc Uᴴ * H * U
        = Uᴴ * (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * U := by rw [← hsp]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
  have hH_tr : H.trace = 1 := by
    have h1 : H.trace = star v ⬝ᵥ v := by
      have h2 : H.trace = ∑ i : Fin m, ∑ j : Fin m, v (i, j) * star (v (i, j)) := by
        dsimp [H]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      rw [h2, dotProduct, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp only [Pi.star_apply]; ring
    rw [h1, hv]
  have hs_unit : ∑ i : Fin m, s i ^ 2 = 1 := by
    have h1 : (Uᴴ * H * U).trace = H.trace := by
      rw [Matrix.trace_mul_cycle, hU_r, Matrix.one_mul]
    rw [hdiag, hH_tr] at h1
    have h2 : ((∑ i : Fin m, lam i : ℝ) : ℂ) = 1 := by
      simpa [Matrix.trace, Matrix.diagonal_apply] using h1
    have h3 : ∑ i : Fin m, lam i = 1 := by exact_mod_cast h2
    simp_rw [hs_sq]; exact h3
  let Rmat : M (Fin m) := Uᴴ * Kv
  have hRR : Rmat * Rmatᴴ = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    dsimp [Rmat]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ Kv Kvᴴ]
    exact hdiag
  by_cases hzero : ∃ i₀ : Fin m, lam i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    let a : Fin m → (Fin m → ℂ) := fun i x => U x i
    let b : Fin m → (Fin m → ℂ) := fun i y => if s i = 0 then 0 else ((s i : ℝ)⁻¹ : ℂ) * Rmat i y
    let u : Fin m → (Fin m × Fin m → ℂ) := fun i p => a i p.1 * b i p.2
    have hR0 : ∀ i, s i = 0 → ∀ y, Rmat i y = 0 := by
      intro i hsi
      have hli : lam i = 0 := by rw [← hs_sq i, hsi]; ring
      have hsum0 : ∑ y : Fin m, Complex.normSq (Rmat i y) = 0 := by
        have h := congrFun (congrFun hRR i) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, hli,
          Complex.ofReal_zero] at h
        have hre := congrArg Complex.re h
        simpa [Complex.mul_conj] using hre
      intro y
      have hy : Complex.normSq (Rmat i y) = 0 := by
        have := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (Rmat i j)) (Finset.mem_univ y)
        linarith [Complex.normSq_nonneg (Rmat i y)]
      exact Complex.normSq_eq_zero.mp hy
    have hv_sum : ∀ p : Fin m × Fin m, v p = ∑ i : Fin m, (s i : ℂ) * u i p := by
      rintro ⟨x, y⟩
      have hKv : U * Rmat = Kv := by dsimp [Rmat]; rw [← Matrix.mul_assoc, hU_r, Matrix.one_mul]
      have h := congrFun (congrFun hKv x) y
      change Kv x y = _
      rw [← h, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [u, a, b]
      by_cases hsi : s i = 0
      · simp [hsi, hR0 i hsi y]
      · simp only [hsi, ite_false]
        have hsc : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi
        field_simp [hsc]
    let S1 : ℝ := ∑ i : Fin m, s i
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun i _ => hs_nn i
    let Q : M (Fin m × Fin m) := S1 • ∑ i : Fin m, (s i) • out (u i)
    have hQ_psd : Q.PosSemidef :=
      (Matrix.posSemidef_sum Finset.univ fun i _ => (out_psd (u i)).smul (hs_nn i)).smul hS1_nn
    have hQ_pt : (pt Q).PosSemidef := by
      have hpt_u : ∀ i : Fin m, pt (out (u i)) = out (fun p : Fin m × Fin m => a i p.1 * star (b i p.2)) := by
        intro i; ext ⟨x, y⟩ ⟨z, w⟩
        simp only [pt, partialTranspose, out, vecMulVec_apply, Pi.star_apply, u, star_mul', star_star]; ring
      have heq : pt Q = S1 • ∑ i : Fin m, (s i) • out (fun p : Fin m × Fin m => a i p.1 * star (b i p.2)) := by
        ext p q; simp only [Q, pt, partialTranspose, Matrix.smul_apply, Matrix.sum_apply, ← hpt_u]
      rw [heq]
      exact (Matrix.posSemidef_sum Finset.univ fun i _ => (out_psd _).smul (hs_nn i)).smul hS1_nn
    have hQ_ge : (Q - out v).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hQ_psd.isHermitian.sub (out_psd v).isHermitian, fun x => ?_⟩
      have hq1 : star x ⬝ᵥ Q *ᵥ x =
          ((S1 * ∑ i : Fin m, s i * Complex.normSq (star (u i) ⬝ᵥ x) : ℝ) : ℂ) := by
        have hterm (i : Fin m) : star x ⬝ᵥ (out (u i)) *ᵥ x = ((Complex.normSq (star (u i) ⬝ᵥ x) : ℝ) : ℂ) := by
          have hmv : (out (u i)) *ᵥ x = (star (u i) ⬝ᵥ x) • u i := by
            ext p; simp [out, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have hc : star x ⬝ᵥ u i = star (star (u i) ⬝ᵥ x) := by simp [dotProduct, mul_comm]
          rw [hc, Complex.star_def, Complex.mul_conj]
        simp only [Q, Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, hterm,
          Complex.real_smul]; push_cast; rfl
      have hq2 : star x ⬝ᵥ (out v) *ᵥ x = ((Complex.normSq (star v ⬝ᵥ x) : ℝ) : ℂ) := by
        have hmv : (out v) *ᵥ x = (star v ⬝ᵥ x) • v := by
          ext p; simp [out, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
        rw [hmv, dotProduct_smul, smul_eq_mul]
        have hc : star x ⬝ᵥ v = star (star v ⬝ᵥ x) := by simp [dotProduct, mul_comm]
        rw [hc, Complex.star_def, Complex.mul_conj]
      rw [Matrix.sub_mulVec, dotProduct_sub, hq1, hq2, ← Complex.ofReal_sub]
      apply ofReal_nonneg_c
      have hsv : star v ⬝ᵥ x = ∑ i : Fin m, (s i : ℂ) * (star (u i) ⬝ᵥ x) := by
        simp only [dotProduct, Pi.star_apply, hv_sum, star_sum, star_mul', Complex.star_def,
          Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro p _; ring
      rw [hsv, Complex.normSq_eq_norm_sq]
      have htri : ‖∑ i : Fin m, (s i : ℂ) * (star (u i) ⬝ᵥ x)‖ ≤
          ∑ i : Fin m, Real.sqrt (s i) * (Real.sqrt (s i) * ‖star (u i) ⬝ᵥ x‖) := by
        calc ‖∑ i : Fin m, (s i : ℂ) * (star (u i) ⬝ᵥ x)‖
            ≤ ∑ i : Fin m, ‖(s i : ℂ) * (star (u i) ⬝ᵥ x)‖ := norm_sum_le _ _
          _ = ∑ i : Fin m, s i * ‖star (u i) ⬝ᵥ x‖ := by
                apply Finset.sum_congr rfl; intro i _
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_nn i)]
          _ = ∑ i : Fin m, Real.sqrt (s i) * (Real.sqrt (s i) * ‖star (u i) ⬝ᵥ x‖) := by
                apply Finset.sum_congr rfl; intro i _
                rw [← mul_assoc, Real.mul_self_sqrt (hs_nn i)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => Real.sqrt (s i)) (fun i => Real.sqrt (s i) * ‖star (u i) ⬝ᵥ x‖)
      have hsq1 : (∑ i : Fin m, Real.sqrt (s i) ^ 2) = S1 := by
        simp only [S1]; apply Finset.sum_congr rfl; intro i _; exact Real.sq_sqrt (hs_nn i)
      have hsq2 : (∑ i : Fin m, (Real.sqrt (s i) * ‖star (u i) ⬝ᵥ x‖) ^ 2) =
          ∑ i : Fin m, s i * Complex.normSq (star (u i) ⬝ᵥ x) := by
        apply Finset.sum_congr rfl; intro i _
        rw [mul_pow, Real.sq_sqrt (hs_nn i), Complex.normSq_eq_norm_sq]
      rw [hsq1, hsq2] at hcs
      linarith [(pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs]
    have htr_u : ∀ i : Fin m, (out (u i)).trace.re ≤ 1 := by
      intro i
      have ha_n : ∑ x : Fin m, Complex.normSq (a i x) = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun hU_l i) i)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.normSq_apply,
          Complex.mul_re, a] using h
      have hb_n : ∑ y : Fin m, Complex.normSq (b i y) ≤ 1 := by
        by_cases hsi : s i = 0
        · simp [b, hsi]
        · have h := congrArg Complex.re (congrFun (congrFun hRR i) i)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
            Complex.ofReal_re, Complex.re_sum] at h
          have hnorm : ∑ y : Fin m, Complex.normSq (Rmat i y) = lam i := by
            rw [← h]
            apply Finset.sum_congr rfl; intro y _
            have hmc : Rmat i y * star (Rmat i y) = (Complex.normSq (Rmat i y) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj]
            rw [hmc, Complex.ofReal_re]
          have hb_calc : ∑ y : Fin m, Complex.normSq (b i y) = (s i ^ 2)⁻¹ * lam i := by
            simp only [b, hsi, ite_false, Complex.normSq_mul, map_inv₀, Complex.normSq_ofReal,
              ← Finset.mul_sum, hnorm, sq, mul_inv]
          rw [hb_calc, hs_sq i, inv_mul_cancel₀ (by rw [← hs_sq i]; exact pow_ne_zero 2 hsi)]
      have htu : (out (u i)).trace.re = (∑ x : Fin m, Complex.normSq (a i x)) * (∑ y : Fin m, Complex.normSq (b i y)) := by
        rw [Finset.sum_mul]
        simp only [out, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, u,
          Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        have hmc : a i x * b i y * star (a i x * b i y) =
            ((Complex.normSq (a i x) * Complex.normSq (b i y) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_mul, Complex.ofReal_mul]
        rw [hmc, Complex.ofReal_re]
      rw [htu, ha_n, one_mul]; exact hb_n
    have hQ_tr : Q.trace.re ≤ S1 ^ 2 := by
      have h1 : Q.trace.re = S1 * ∑ i : Fin m, s i * (out (u i)).trace.re := by
        simp [Q, trace_smul, trace_sum, Complex.real_smul, Complex.re_sum]
      rw [h1, sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs_nn i) (htr_u i)) hS1_nn
    have hS1_sq : S1 ^ 2 ≤ (m : ℝ) - 1 := by
      have hsi0 : s i₀ = 0 := by dsimp [s]; rw [hi₀, Real.sqrt_zero]
      have hS1_er : S1 = ∑ i ∈ Finset.univ.erase i₀, s i := by
        have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀); linarith
      rw [hS1_er]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀) (fun _ => (1 : ℝ)) s
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hcs
      have hs_er : ∑ i ∈ Finset.univ.erase i₀, s i ^ 2 ≤ 1 := by
        rw [← hs_unit]; exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (s i)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hcast] at hcs; nlinarith
    refine ⟨Q, 0, le_rfl, hQ_psd, hQ_pt, hQ_ge, by simpa using hQ_psd, ?_⟩
    linarith
  · push Not at hzero
    have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn i) (Ne.symm (hzero i)))
    let V : M (Fin m) := Matrix.of fun j i => star (((s i : ℝ)⁻¹ : ℂ) * Rmat i j)
    have hV_l : Vᴴ * V = 1 := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, star_star,
        Matrix.one_apply, star_mul']
      have h1 : (∑ x : Fin m, ((s i : ℝ)⁻¹ : ℂ) * Rmat i x * (star (Rmat k x) * star (((s k : ℝ)⁻¹ : ℂ)))) =
          ((s i : ℝ)⁻¹ : ℂ) * ((s k : ℝ)⁻¹ : ℂ) * (Rmat * Rmatᴴ) i k := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        have hst : star (((s k : ℝ)⁻¹ : ℂ)) = ((s k : ℝ)⁻¹ : ℂ) := by
          rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
        rw [hst]; ring
      have h2 : (∑ j : Fin m, ((s i : ℝ)⁻¹ : ℂ) * Rmat i j * (star (((s k : ℝ)⁻¹ : ℂ)) * star (Rmat k j))) =
          ((s i : ℝ)⁻¹ : ℂ) * ((s k : ℝ)⁻¹ : ℂ) * (Rmat * Rmatᴴ) i k := by
        rw [← h1]; apply Finset.sum_congr rfl; intro x _; ring
      rw [h2, hRR, Matrix.diagonal_apply]
      by_cases hik : i = k
      · subst hik; simp only [ite_true]
        rw [← hs_sq i]
        have hsc : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
        push_cast; field_simp [hsc]
      · simp [hik]
    let W : M (Fin m × Fin m) := U ⊗ₖ Vᴴᵀ
    have hW_r : W * Wᴴ = 1 := by
      dsimp [W]
      have hkc : (U ⊗ₖ Vᴴᵀ)ᴴ = Uᴴ ⊗ₖ (Vᴴᵀ)ᴴ := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp [Matrix.conjTranspose_apply, star_mul']
      rw [hkc, ← mul_kronecker_mul, hU_r]
      have hVt : Vᴴᵀ * (Vᴴᵀ)ᴴ = 1 := by
        have heq : (Vᴴᵀ)ᴴ = Vᵀ := by ext i j; simp
        have hV_r : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_l
        rw [heq, ← Matrix.transpose_mul, hV_r, Matrix.transpose_one]
      rw [hVt, one_kronecker_one]
    let ψ : Fin m × Fin m → ℂ := fun p => if p.1 = p.2 then (s p.1 : ℂ) else 0
    have hWv : W *ᵥ ψ = v := by
      ext ⟨x, y⟩
      simp only [W, mulVec, dotProduct, Matrix.kronecker_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, V, Matrix.of_apply, star_star, ψ, Fintype.sum_prod_type]
      have hsum : (∑ a : Fin m, ∑ b : Fin m,
            U x a * (((s b : ℝ)⁻¹ : ℂ) * Rmat b y) * (if a = b then (s a : ℂ) else 0)) =
          ∑ a : Fin m, U x a * Rmat a y := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_eq_single a]
        · simp only [ite_true]
          have hsc : (s a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos a).ne'
          field_simp [hsc]
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      rw [hsum]
      have hKv : U * Rmat = Kv := by dsimp [Rmat]; rw [← Matrix.mul_assoc, hU_r, Matrix.one_mul]
      exact congrFun (congrFun hKv x) y
    have hW_out : W * out ψ * Wᴴ = out v := by
      ext p q
      have h1 : (W * out ψ * Wᴴ) p q = (W *ᵥ ψ) p * star ((W *ᵥ ψ) q) := by
        simp only [Matrix.mul_apply, out, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply,
          mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _; ring
      rw [h1, hWv]; rfl
    obtain ⟨α, p, hα, hp, hcost, hdom_r⟩ := hdom hs_nn hs_unit
    let Ω : Fin m × Fin m → ℂ := fun q => if q.1 = q.2 then 1 else 0
    let Q₀ : M (Fin m × Fin m) :=
      α • ((1 : M (Fin m × Fin m)) + out Ω) +
      ∑ i : Fin m, (p i) • out (Pi.single (i, i) 1)
    have hQ₀_sub_α : (Q₀ - α • (1 : M (Fin m × Fin m))).PosSemidef := by
      have heq : Q₀ - α • (1 : M (Fin m × Fin m)) =
          α • out Ω + ∑ i : Fin m, (p i) • out (Pi.single (i, i) 1) := by
        dsimp [Q₀]; rw [smul_add]; abel
      rw [heq]
      exact ((out_psd Ω).smul hα).add
        (Matrix.posSemidef_sum Finset.univ fun i _ => (out_psd _).smul (hp i))
    have hQ₀_psd : Q₀.PosSemidef := by
      have heq : Q₀ = α • (1 : M (Fin m × Fin m)) + (Q₀ - α • 1) := by abel
      rw [heq]; exact (Matrix.PosSemidef.one.smul hα).add hQ₀_sub_α
    have hQ₀_pt : (pt Q₀).PosSemidef := by
      have hpt_e : ∀ i : Fin m, pt (out (Pi.single (i, i) (1 : ℂ))) = out (Pi.single (i, i) 1) := by
        intro i; ext ⟨a, b⟩ ⟨c, d⟩
        simp only [pt, partialTranspose, out, vecMulVec_apply, Pi.star_apply, Pi.single_apply, Prod.mk.injEq]
        by_cases h1 : a = i <;> by_cases h2 : b = i <;> by_cases h3 : c = i <;> by_cases h4 : d = i <;>
          simp [h1, h2, h3, h4]
      have heq : pt Q₀ = α • pt ((1 : M (Fin m × Fin m)) + out Ω) +
          ∑ i : Fin m, (p i) • out (Pi.single (i, i) 1) := by
        ext r c
        have hsum_pt : pt (∑ i : Fin m, (p i) • out (Pi.single (i, i) 1)) r c =
            (∑ i : Fin m, (p i) • out (Pi.single (i, i) 1)) r c := by
          simp only [pt, partialTranspose, Matrix.sum_apply, Matrix.smul_apply]
          apply Finset.sum_congr rfl; intro i _
          have := congrFun (congrFun (hpt_e i) r) c
          simp only [pt, partialTranspose] at this
          rw [this]
        change (α • ((1 : M (Fin m × Fin m)) + out Ω) + ∑ i : Fin m, (p i) • out (Pi.single (i, i) 1)) (r.1, c.2) (c.1, r.2) = _
        rw [Matrix.add_apply, Matrix.add_apply]
        congr 1
      rw [heq]
      exact ((omega_swap_psd m).smul hα).add
        (Matrix.posSemidef_sum Finset.univ fun i _ => (out_psd _).smul (hp i))
    have hQ₀_ge : (Q₀ - out ψ).PosSemidef := by
      have hdom_c := real_psd_lift_complex hdom_r
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hQ₀_psd.isHermitian.sub (out_psd ψ).isHermitian, fun x => ?_⟩
      let y : Fin m → ℂ := fun i => x (i, i)
      have hdiff : star x ⬝ᵥ (Q₀ - out ψ) *ᵥ x =
          ((α * ∑ a : Fin m, ∑ b : Fin m, if a = b then (0 : ℝ) else Complex.normSq (x (a, b)) : ℝ) : ℂ) +
          star y ⬝ᵥ ((α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
            Matrix.diagonal p - vecMulVec s s).map Complex.ofReal) *ᵥ y := by
        have h1 : star x ⬝ᵥ ((1 : M (Fin m × Fin m)) *ᵥ x) =
            ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b) := by
          simp [dotProduct, Fintype.sum_prod_type]
        have h2 : star x ⬝ᵥ (out Ω *ᵥ x) = ∑ a : Fin m, ∑ b : Fin m, star (y a) * y b := by
          simp only [out, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Ω, Fintype.sum_prod_type,
            Finset.mul_sum, y]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single a]
          · simp only [ite_true, one_mul]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_eq_single b]; · simp
            · intro d _ hd; simp [Ne.symm hd]
            · intro hb; exact absurd (Finset.mem_univ _) hb
          · intro b _ hb; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have h3 : star x ⬝ᵥ (out ψ *ᵥ x) = ∑ a : Fin m, ∑ b : Fin m, (s a : ℂ) * (s b : ℂ) * (star (y a) * y b) := by
          simp only [out, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, ψ, Fintype.sum_prod_type,
            Finset.mul_sum, y]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single a]
          · simp only [ite_true]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_eq_single b]
            · simp only [ite_true, Complex.star_def, Complex.conj_ofReal]; ring
            · intro d _ hd; simp [Ne.symm hd]
            · intro hb; exact absurd (Finset.mem_univ _) hb
          · intro b _ hb; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        have h4 : ∀ i : Fin m, star x ⬝ᵥ (out (Pi.single (i, i) 1) *ᵥ x) = star (y i) * y i := by
          intro i
          simp only [out, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.single_apply, y]
          rw [Finset.sum_eq_single (i, i)]
          · rw [Finset.sum_eq_single (i, i)]; · simp
            · intro q _ hq; simp [hq]
            · intro hi; exact absurd (Finset.mem_univ _) hi
          · intro q _ hq; simp [hq]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        have hsplit : (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b)) =
            (∑ a : Fin m, ∑ b : Fin m, if a = b then (0 : ℂ) else ((Complex.normSq (x (a, b)) : ℝ) : ℂ)) +
            ∑ a : Fin m, star (y a) * y a := by
          have hdiag_eq : (∑ a : Fin m, star (y a) * y a) =
              ∑ a : Fin m, ∑ b : Fin m, if a = b then star (x (a, b)) * x (a, b) else 0 := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]; · simp [y]
            · intro b _ hb; simp [Ne.symm hb]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          rw [hdiag_eq, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro b _
          by_cases hab : a = b
          · simp [hab]
          · simp only [hab, ite_false, add_zero, Complex.star_def, mul_comm, Complex.mul_conj]
        have hLHS : star x ⬝ᵥ (Q₀ - out ψ) *ᵥ x =
            (α : ℂ) * ((∑ a : Fin m, ∑ b : Fin m, if a = b then (0 : ℂ) else ((Complex.normSq (x (a, b)) : ℝ) : ℂ)) +
              ∑ a : Fin m, star (y a) * y a) +
            (α : ℂ) * (∑ a : Fin m, ∑ b : Fin m, star (y a) * y b) +
            (∑ a : Fin m, (p a : ℂ) * (star (y a) * y a)) -
            (∑ a : Fin m, ∑ b : Fin m, (s a : ℂ) * (s b : ℂ) * (star (y a) * y b)) := by
          dsimp only [Q₀]
          rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add,
            Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add,
            Matrix.sum_mulVec, dotProduct_sum]
          have hsum4 : ∑ i : Fin m, star x ⬝ᵥ ((p i) • out (Pi.single (i, i) 1)) *ᵥ x =
              ∑ a : Fin m, (p a : ℂ) * (star (y a) * y a) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Matrix.smul_mulVec, dotProduct_smul, h4 i, Complex.real_smul]
          rw [h1, h2, h3, hsum4, hsplit, Complex.real_smul]; ring
        have hM_rhs : star y ⬝ᵥ ((α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
              Matrix.diagonal p - vecMulVec s s).map Complex.ofReal) *ᵥ y =
            (α : ℂ) * (∑ a : Fin m, star (y a) * y a) +
            (α : ℂ) * (∑ a : Fin m, ∑ b : Fin m, star (y a) * y b) +
            (∑ a : Fin m, (p a : ℂ) * (star (y a) * y a)) -
            (∑ a : Fin m, ∑ b : Fin m, (s a : ℂ) * (s b : ℂ) * (star (y a) * y b)) := by
          simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply,
            vecMulVec_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum]
          have hterm (a b : Fin m) :
              star (y a) * (((α * ((if a = b then (1 : ℝ) else 0) + 1) + (if a = b then p a else 0) - s a * s b : ℝ) : ℂ) * y b) =
              (α : ℂ) * (if a = b then star (y a) * y a else 0) +
              (α : ℂ) * (star (y a) * y b) +
              (if a = b then (p a : ℂ) * (star (y a) * y a) else 0) -
              (s a : ℂ) * (s b : ℂ) * (star (y a) * y b) := by
            by_cases hab : a = b
            · subst hab; simp only [ite_true]; push_cast; ring
            · simp only [hab, ite_false]; push_cast; ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2; congr 1
          · congr 1; apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]; · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]; · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro ha; exact absurd (Finset.mem_univ _) ha
        rw [hLHS, hM_rhs]
        have hite_cast : ((α * ∑ a : Fin m, ∑ b : Fin m,
              if a = b then (0 : ℝ) else Complex.normSq (x (a, b)) : ℝ) : ℂ) =
            (α : ℂ) * ∑ a : Fin m, ∑ b : Fin m, if a = b then (0 : ℂ) else ((Complex.normSq (x (a, b)) : ℝ) : ℂ) := by
          push_cast
          congr 1
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
        rw [hite_cast]; ring
      rw [hdiff]
      exact add_nonneg (ofReal_nonneg_c (mul_nonneg hα
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> [exact le_rfl; exact Complex.normSq_nonneg _])))
        (hdom_c.dotProduct_mulVec_nonneg y)
    let Q : M (Fin m × Fin m) := W * Q₀ * Wᴴ
    have hQ_psd : Q.PosSemidef := hQ₀_psd.mul_mul_conjTranspose_same W
    have hQ_pt : (pt Q).PosSemidef := by
      dsimp [Q, W]; rw [kPT_local]; exact hQ₀_pt.mul_mul_conjTranspose_same _
    have hQ_ge : (Q - out v).PosSemidef := by
      have heq : Q - out v = W * (Q₀ - out ψ) * Wᴴ := by
        rw [← hW_out]; dsimp [Q]; rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]; exact hQ₀_ge.mul_mul_conjTranspose_same W
    have hQ_floor : (Q - α • (1 : M (Fin m × Fin m))).PosSemidef := by
      have heq : Q - α • (1 : M (Fin m × Fin m)) = W * (Q₀ - α • 1) * Wᴴ := by
        dsimp [Q]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW_r]
      rw [heq]; exact hQ₀_sub_α.mul_mul_conjTranspose_same W
    have hQ_tr : Q.trace.re - α ≤ C := by
      have htrW : Q.trace = Q₀.trace := by
        dsimp [Q]
        rw [Matrix.trace_mul_comm (W * Q₀) Wᴴ, ← Matrix.mul_assoc,
          mul_eq_one_comm.mp hW_r, Matrix.one_mul]
      have htr0 : Q₀.trace.re = ((m : ℝ) ^ 2 + (m : ℝ)) * α + ∑ i : Fin m, p i := by
        have htr1 : (1 : M (Fin m × Fin m)).trace = (((m : ℝ) ^ 2 : ℝ) : ℂ) := by
          simp [Matrix.trace, sq]
        have htrOm : (out Ω).trace = ((m : ℝ) : ℂ) := by
          simp only [out, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, Ω,
            Fintype.sum_prod_type]
          have h1 : ∀ a : Fin m, (∑ b : Fin m, (if a = b then (1 : ℂ) else 0) * star (if a = b then 1 else 0)) = 1 := by
            intro a; rw [Finset.sum_eq_single a]; · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          simp_rw [h1]; simp
        have htrE : ∀ i : Fin m, (out (Pi.single (i, i) (1 : ℂ))).trace = 1 := by
          intro i; simp [out, Matrix.trace, vecMulVec_apply, Pi.single_apply]
        simp only [Q₀, trace_add, trace_smul, trace_sum, htr1, htrOm, htrE, Complex.real_smul,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
          Complex.one_re, Complex.one_im]
        ring_nf
      rw [htrW, htr0]; linarith
    exact ⟨Q, α, hα, hQ_psd, hQ_pt, hQ_ge, hQ_floor, hQ_tr⟩

theorem rank_one_ppt_floor_repair {m : ℕ} (hm : 2 ≤ m) {v : Fin m × Fin m → ℂ}
    (hv : star v ⬝ᵥ v = 1) :
    ∃ (Q : M (Fin m × Fin m)) (α : ℝ),
      0 ≤ α ∧ Q.PosSemidef ∧ (pt Q).PosSemidef ∧ (Q - out v).PosSemidef ∧
      (Q - α • (1 : M (Fin m × Fin m))).PosSemidef ∧
      Q.trace.re - α ≤ squareBoundExplicit m :=
  rank_one_ppt_floor_repair_of_dom hm (squareBoundExplicit_gt_sub_one hm)
    (fun hs_nn hs_unit => exists_iso_diag_domination_explicit hm hs_nn hs_unit) hv

/-! ### Part 3: Universal Strict Square-Dimension Upper Bound & Separation -/

theorem upper_of_ppt_floor_repair {R Q Xp Y : M (I × J)} (hr : state R)
    (hXp : Xp.PosSemidef) (hY : Y.PosSemidef)
    (hsplit : Xp - Y = pt R) (hY_tr : Y.trace.re = neg R) (hN_nn : 0 ≤ neg R)
    {α : ℝ} (hα : 0 ≤ α) (hQ_psd : Q.PosSemidef) (hQ_pt : (pt Q).PosSemidef)
    (hQ_ge : (Q - Y).PosSemidef) (hQ_floor : (Q - α • (1 : M (I × J))).PosSemidef)
    (hα_le_q : α ≤ Q.trace.re) :
    let q := Q.trace.re
    opt R ≤ ((q - α) + q * neg R) / (1 + q) := by
  dsimp only
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by dsimp [X]; rw [partialTranspose_trace]; exact hr.2
  let q : ℝ := Q.trace.re
  have hq0 : 0 ≤ q := (Complex.nonneg_iff.mp hQ_psd.trace_nonneg).1
  have hden : 0 < 1 + q := by positivity
  have qt : Q.trace = (q : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hQ_psd.trace_nonneg).2.symm
  have hX_plus_Q : (X + Q).PosSemidef := by
    have heq : X + Q = Xp + (Q - Y) := by dsimp [X]; rw [← hsplit]; abel
    rw [heq]; exact hXp.add hQ_ge
  let W := (1 + q)⁻¹ • (X + Q)
  have hW_psd : W.PosSemidef := hX_plus_Q.smul (inv_nonneg.mpr hden.le)
  have hW_tr : W.trace = 1 := by
    rw [show W = (1 + q)⁻¹ • (X + Q) from rfl, trace_smul, trace_add, tx, qt, Complex.real_smul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hden.ne', Complex.ofReal_one]
  have hS_ppt : ppt (pt W) := by
    refine ⟨⟨?_, ?_⟩, by unfold pt; rw [partialTranspose_involutive]; exact hW_psd⟩
    · have heq : pt W = (1 + q)⁻¹ • (R + pt Q) := by
        ext i j; simp [W, X, pt, partialTranspose, Complex.real_smul]
      rw [heq]; exact (hr.1.add hQ_pt).smul (inv_nonneg.mpr hden.le)
    · unfold pt; rw [partialTranspose_trace]; exact hW_tr
  have hN1 : 0 < 1 + neg R := by linarith
  let P := (1 + neg R)⁻¹ • Xp
  have hP_psd : P.PosSemidef := hXp.smul (inv_nonneg.mpr hN1.le)
  have hXp_tr_re : Xp.trace.re = 1 + neg R := by
    have h1 := congrArg (fun M : M (I × J) => M.trace.re) hsplit
    rw [trace_sub, Complex.sub_re, show (pt R).trace = 1 from tx, Complex.one_re, hY_tr] at h1
    linarith
  have hXp_tr : Xp.trace = ((1 + neg R : ℝ) : ℂ) :=
    Complex.ext hXp_tr_re (Complex.nonneg_iff.mp hXp.trace_nonneg).2.symm
  have hP_tr : P.trace = 1 := by
    rw [show P = (1 + neg R)⁻¹ • Xp from rfl, trace_smul, hXp_tr, Complex.real_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hN1.ne', Complex.ofReal_one]
  have hP_le1 : ((1 : M (I × J)) - P).PosSemidef := psd_le_one_of_trace_one hP_psd hP_tr
  let Z := (1 + q)⁻¹ • (Q + q • Y - α • P)
  have hZ_psd : Z.PosSemidef := by
    have hQP : (Q - α • P).PosSemidef := by
      have heq : Q - α • P = (Q - α • (1 : M (I × J))) + α • (1 - P) := by rw [smul_sub]; abel
      rw [heq]; exact hQ_floor.add (hP_le1.smul hα)
    have heq : Q + q • Y - α • P = (Q - α • P) + q • Y := by abel
    rw [show Z = (1 + q)⁻¹ • ((Q - α • P) + q • Y) by unfold Z; rw [heq]]
    exact (hQP.add (hY.smul hq0)).smul (inv_nonneg.mpr hden.le)
  have hpos : (X - W + Z).PosSemidef := by
    have heq : X - W + Z = ((q * (1 + neg R) - α) / (1 + q)) • P := by
      have hW1 : (1 + q) • W = X + Q := smul_inv_smul₀ hden.ne' _
      have hZ1 : (1 + q) • Z = Q + q • Y - α • P := smul_inv_smul₀ hden.ne' _
      have hXp_eq : (1 + neg R) • P = Xp := smul_inv_smul₀ hN1.ne' _
      have hXY : X + Y = Xp := by dsimp [X]; rw [← hsplit]; abel
      have hsc : (1 + q) • (((q * (1 + neg R) - α) / (1 + q)) • P) =
          (q * (1 + neg R) - α) • P := by
        rw [smul_smul, mul_div_cancel₀ _ hden.ne']
      apply smul_right_injective (M (I × J)) hden.ne'
      dsimp only
      rw [smul_add, smul_sub, hW1, hZ1, hsc, sub_smul, mul_smul, hXp_eq, ← hXY, add_smul, one_smul, smul_add]
      abel
    rw [heq]
    exact hP_psd.smul (div_nonneg (by nlinarith) hden.le)
  have hu := traceNorm_le_of_posSemidef_repair (hx.sub hW_psd.isHermitian) hZ_psd hpos
  rw [trace_sub, tx, hW_tr, sub_self, Complex.zero_re] at hu
  have hZ_tr : Z.trace.re = ((q - α) + q * neg R) / (1 + q) := by
    unfold Z
    rw [trace_smul, trace_sub, trace_add, trace_smul, trace_smul, hP_tr]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.add_re, Complex.one_re, hY_tr]
    change (1 + q)⁻¹ * (q + q * neg R - α * 1) = ((q - α) + q * neg R) / (1 + q)
    ring
  have hdist : dist R (pt W) ≤ ((q - α) + q * neg R) / (1 + q) := by
    unfold dist pt; rw [partialTranspose_involutive]
    change tn (X - W) / 2 ≤ _; unfold tn; rw [hZ_tr] at hu; linarith
  have hbdd : BddBelow {d | ∃ S, ppt S ∧ d = dist R S} :=
    ⟨0, by rintro _ ⟨S, _, rfl⟩; exact div_nonneg (traceNorm_nonneg _) (by norm_num)⟩
  exact le_trans (csInf_le hbdd ⟨pt W, hS_ppt, rfl⟩) hdist

theorem square_universal_upper_of_rank_one {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC_gt1 : 1 < C)
    (hrep : ∀ {v : Fin m × Fin m → ℂ}, star v ⬝ᵥ v = 1 →
      ∃ (Q : M (Fin m × Fin m)) (α : ℝ),
        0 ≤ α ∧ Q.PosSemidef ∧ (pt Q).PosSemidef ∧ (Q - out v).PosSemidef ∧
        (Q - α • (1 : M (Fin m × Fin m))).PosSemidef ∧ Q.trace.re - α ≤ C)
    {R : M (Fin m × Fin m)} (hr : state R) :
    opt R ≤ C * neg R ∧ (0 < neg R → opt R < C * neg R) := by
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by dsimp [X]; rw [partialTranspose_trace]; exact hr.2
  obtain ⟨hsp, horth⟩ := hermitian_spectral_sum hx
  let e : Fin m × Fin m → (Fin m × Fin m → ℂ) := fun k p => (hx.eigenvectorUnitary : M (Fin m × Fin m)) p k
  let μ : Fin m × Fin m → ℝ := hx.eigenvalues
  let Xp : M (Fin m × Fin m) := ∑ k, max (μ k) 0 • out (e k)
  let Y : M (Fin m × Fin m) := ∑ k, max (-μ k) 0 • out (e k)
  have hXp_psd : Xp.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ => (out_psd _).smul (le_max_right _ _)
  have hY_psd : Y.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ => (out_psd _).smul (le_max_right _ _)
  have hsplit : Xp - Y = X := by
    rw [hsp]; dsimp [Xp, Y, e, μ]; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hsub : max (hx.eigenvalues k) 0 - max (-hx.eigenvalues k) 0 = hx.eigenvalues k := by
      by_cases h : 0 ≤ hx.eigenvalues k
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · push Not at h; rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, ← sub_mul,
      ← Complex.ofReal_sub, hsub]
  have hout_mul (k l : Fin m × Fin m) : out (e k) * out (e l) = if k = l then out (e k) else 0 := by
    ext p q
    simp only [Matrix.mul_apply, out, vecMulVec_apply, Pi.star_apply]
    have h1 : (∑ r, e k p * star (e k r) * (e l r * star (e l q))) =
        e k p * star (e l q) * (star (e k) ⬝ᵥ e l) := by
      rw [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      simp only [Pi.star_apply]; ring
    rw [h1, horth k l]
    by_cases hkl : k = l
    · subst hkl; simp [vecMulVec_apply]
    · simp [hkl]
  have hXpY_sq : (Xp + Y) * (Xp + Y) = X * X := by
    have hB : Xp + Y = ∑ k, |μ k| • out (e k) := by
      dsimp [Xp, Y]; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      have ha : max (μ k) 0 + max (-μ k) 0 = |μ k| := by
        by_cases h : 0 ≤ μ k
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
        · push Not at h; rw [max_eq_right h.le, max_eq_left (by linarith), abs_of_neg h]; ring
      rw [← add_smul, ha]
    have hsq_sum (c : Fin m × Fin m → ℝ) :
        (∑ k, c k • out (e k)) * (∑ l, c l • out (e l)) = ∑ k, (c k ^ 2) • out (e k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · rw [Matrix.smul_mul, Matrix.mul_smul, hout_mul]; simp only [ite_true, smul_smul, sq]
      · intro l _ hlk; rw [Matrix.smul_mul, Matrix.mul_smul, hout_mul]; simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    rw [hB, hsq_sum]
    have hX_real : X = ∑ k, (μ k) • out (e k) := by
      rw [hsp]; apply Finset.sum_congr rfl; intro k _; ext p q; simp [Complex.real_smul, μ, e]
    rw [hX_real, hsq_sum]
    apply Finset.sum_congr rfl; intro k _; rw [sq_abs]
  have htnX : tn X = (Xp + Y).trace.re := tn_eq_of_psd_sq hx (hXp_psd.add hY_psd) hXpY_sq
  have hY_tr : Y.trace.re = neg R := by
    have h1 := congrArg (fun M : M (Fin m × Fin m) => M.trace.re) hsplit
    rw [trace_sub, Complex.sub_re, tx, Complex.one_re] at h1
    rw [trace_add, Complex.add_re] at htnX
    unfold neg; dsimp only [X] at htnX h1; linarith
  have hN_nn : 0 ≤ neg R := by rw [← hY_tr]; exact (Complex.nonneg_iff.mp hY_psd.trace_nonneg).1
  have hunit : ∀ k, star (e k) ⬝ᵥ e k = 1 := fun k => by
    have h := horth k k; simp only [ite_true] at h; exact h
  choose Qk αk hαk hQk_psd hQk_pt hQk_ge hQk_fl hQk_tr using
    fun k => hrep (hunit k)
  let Q : M (Fin m × Fin m) := ∑ k, max (-μ k) 0 • Qk k
  let α : ℝ := ∑ k, max (-μ k) 0 * αk k
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun k _ => mul_nonneg (le_max_right _ _) (hαk k)
  have hQ_psd : Q.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ => (hQk_psd k).smul (le_max_right _ _)
  have hQ_pt : (pt Q).PosSemidef := by
    have heq : pt Q = ∑ k, max (-μ k) 0 • pt (Qk k) := by ext p q; simp [Q, pt, partialTranspose]
    rw [heq]; exact Matrix.posSemidef_sum Finset.univ fun k _ => (hQk_pt k).smul (le_max_right _ _)
  have hQ_ge : (Q - Y).PosSemidef := by
    have heq : Q - Y = ∑ k, max (-μ k) 0 • (Qk k - out (e k)) := by
      dsimp [Q, Y]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [smul_sub]
    rw [heq]; exact Matrix.posSemidef_sum Finset.univ fun k _ => (hQk_ge k).smul (le_max_right _ _)
  have hQ_fl : (Q - α • (1 : M (Fin m × Fin m))).PosSemidef := by
    have heq : Q - α • (1 : M (Fin m × Fin m)) = ∑ k, max (-μ k) 0 • (Qk k - αk k • 1) := by
      dsimp [Q, α]; rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [smul_sub, smul_smul]
    rw [heq]; exact Matrix.posSemidef_sum Finset.univ fun k _ => (hQk_fl k).smul (le_max_right _ _)
  have htr_e : ∀ k, (out (e k)).trace.re = 1 := fun k => by
    have h1 : (out (e k)).trace = star (e k) ⬝ᵥ e k := by
      simp [out, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
    rw [h1, hunit k, Complex.one_re]
  have hY_sum : ∑ k : Fin m × Fin m, max (-μ k) 0 = neg R := by
    rw [← hY_tr]; simp [Y, trace_sum, trace_smul, Complex.real_smul, Complex.re_sum, htr_e]
  have hq_sub_α : Q.trace.re - α ≤ C * neg R := by
    have h1 : Q.trace.re - α = ∑ k, max (-μ k) 0 * ((Qk k).trace.re - αk k) := by
      simp only [Q, α, trace_sum, trace_smul, Complex.real_smul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h1, ← hY_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hQk_tr k) (le_max_right _ _)
  have hα_le_q : α ≤ Q.trace.re := by
    have htr1 : (1 : M (Fin m × Fin m)).trace.re = (m : ℝ) ^ 2 := by
      have h : (1 : M (Fin m × Fin m)).trace = (((m : ℝ) ^ 2 : ℝ) : ℂ) := by
        simp [Matrix.trace, sq]
      rw [h, Complex.ofReal_re]
    have h := (Complex.nonneg_iff.mp hQ_fl.trace_nonneg).1
    rw [trace_sub, trace_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr1] at h
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hub := upper_of_ppt_floor_repair hr hXp_psd hY_psd hsplit hY_tr hN_nn hα_nn
    hQ_psd hQ_pt hQ_ge hQ_fl hα_le_q
  dsimp only at hub
  let q := Q.trace.re
  have hq0 : 0 ≤ q := (Complex.nonneg_iff.mp hQ_psd.trace_nonneg).1
  have hden : 0 < 1 + q := by positivity
  change opt R ≤ (q - α + q * neg R) / (1 + q) at hub
  change q - α ≤ C * neg R at hq_sub_α
  constructor
  · refine hub.trans ?_
    rw [div_le_iff₀ hden]
    have hqN : q * neg R ≤ C * neg R * q := by
      have h1 : 0 ≤ q * neg R := mul_nonneg hq0 hN_nn
      calc q * neg R = 1 * (q * neg R) := (one_mul _).symm
        _ ≤ C * (q * neg R) := mul_le_mul_of_nonneg_right hC_gt1.le h1
        _ = C * neg R * q := by ring
    linarith
  · intro hN_pos
    have hq_ge_N : neg R ≤ q := by
      have h := (Complex.nonneg_iff.mp hQ_ge.trace_nonneg).1
      rw [trace_sub, Complex.sub_re, hY_tr] at h; linarith
    have hq_pos : 0 < q := lt_of_lt_of_le hN_pos hq_ge_N
    refine lt_of_le_of_lt hub ?_
    rw [div_lt_iff₀ hden]
    have hqN : q * neg R < C * neg R * q := by
      have h1 : 0 < q * neg R := mul_pos hq_pos hN_pos
      calc q * neg R = 1 * (q * neg R) := (one_mul _).symm
        _ < C * (q * neg R) := mul_lt_mul_of_pos_right hC_gt1 h1
        _ = C * neg R * q := by ring
    linarith

theorem square_universal_upper {m : ℕ} (hm : 2 ≤ m) {R : M (Fin m × Fin m)} (hr : state R) :
    opt R ≤ squareBoundExplicit m * neg R ∧ (0 < neg R → opt R < squareBoundExplicit m * neg R) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact square_universal_upper_of_rank_one hm (by linarith [squareBoundExplicit_gt_sub_one hm])
    (fun hv => rank_one_ppt_floor_repair hm hv) hr

theorem square_sharpConstant_strict_separation {m : ℕ} (hm : 2 ≤ m) :
    sharpConstant m m ≤ squareBoundExplicit m ∧ squareBoundExplicit m < (m : ℝ) := by
  refine ⟨?_, squareBoundExplicit_lt_dim hm⟩
  unfold sharpConstant
  let S : Set ℝ := {r : ℝ | ∃ R : M (Fin m × Fin m), state R ∧ 0 < neg R ∧ r = opt R / neg R}
  change sSup S ≤ squareBoundExplicit m
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨R, hR, hpos, rfl⟩
    exact (div_le_iff₀ hpos).mpr (square_universal_upper hm hR).1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [squareBoundExplicit_gt_sub_one hm]

theorem square_sharpConstant_three_upper :
    sharpConstant 3 3 ≤ 44 / 15 ∧ sharpConstant 3 3 < 3 := by
  obtain ⟨h1, h2⟩ := square_sharpConstant_strict_separation (m := 3) (by norm_num)
  rw [squareBoundExplicit_three] at h1 h2
  exact ⟨h1, lt_of_le_of_lt h1 (by norm_num)⟩

/-! ### Part 4: Exact Hard Barrier & Structural Dual Collapse Bound -/

theorem ppt_floor_hard_barrier {m : ℕ} (hm : 2 ≤ m) {Q : M (Fin m × Fin m)} {α : ℝ}
    (hQ_pt : (pt Q).PosSemidef)
    (hQ_phi : (Q - out (fun p : Fin m × Fin m => if p.1 = p.2 then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0)).PosSemidef)
    (hQ_floor : (Q - α • (1 : M (Fin m × Fin m))).PosSemidef) :
    (m : ℝ) - 1 / ((m : ℝ) + 1) ≤ Q.trace.re - α := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let Φ : Fin m × Fin m → ℂ := fun p => if p.1 = p.2 then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0
  let Ω : Fin m × Fin m → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hsq : (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hm_pos.le]
  have hout_eq : (m : ℝ) • out Φ = out Ω := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.smul_apply, out, vecMulVec_apply, Pi.star_apply, Φ, Ω, Complex.real_smul]
    by_cases h1 : a = b <;> by_cases h2 : c = d
    · simp only [h1, h2, ite_true]
      rw [hsq, ← Complex.ofReal_mul, mul_inv_cancel₀ hm_pos.ne']; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hPanti_psd : (pt ((1 : M (Fin m × Fin m)) - out Ω)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨partialTranspose_isHermitian (Matrix.isHermitian_one.sub (out_psd Ω).isHermitian), fun x => ?_⟩
    have hpt : ∀ a b c d : Fin m,
        pt ((1 : M (Fin m × Fin m)) - out Ω) (a, b) (c, d) =
        (if a = c ∧ b = d then (1 : ℂ) else 0) - (if a = d ∧ c = b then 1 else 0) := by
      intro a b c d
      simp only [pt, partialTranspose, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, out,
        vecMulVec_apply, Pi.star_apply, Ω]
      by_cases h1 : a = d <;> by_cases h2 : c = b <;> simp [h1, h2, eq_comm]
    have heval : star x ⬝ᵥ pt ((1 : M (Fin m × Fin m)) - out Ω) *ᵥ x =
        (((1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, Complex.normSq (x (a, b) - x (b, a)) : ℝ) : ℂ) := by
      have hsplit : star x ⬝ᵥ pt ((1 : M (Fin m × Fin m)) - out Ω) *ᵥ x =
          (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b)) -
          (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (b, a)) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, hpt, sub_mul, Finset.sum_sub_distrib,
          mul_sub, Pi.star_apply]
        congr 1
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; congr 1
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]; · simp
            · intro d _ hd; simp [Ne.symm hd]
            · intro hb; exact absurd (Finset.mem_univ _) hb
          · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; congr 1
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]; · simp
            · intro d _ hd; simp [Ne.symm hd]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc]
          · intro hb; exact absurd (Finset.mem_univ _) hb
      rw [hsplit]
      have hsym1 : (∑ a : Fin m, ∑ b : Fin m, star (x (b, a)) * x (b, a)) =
          ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b) := by rw [Finset.sum_comm]
      have hsym2 : (∑ a : Fin m, ∑ b : Fin m, star (x (b, a)) * x (a, b)) =
          ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (b, a) := by rw [Finset.sum_comm]
      have hnorm : ∀ a b : Fin m,
          ((Complex.normSq (x (a, b) - x (b, a)) : ℝ) : ℂ) =
          star (x (a, b)) * x (a, b) + star (x (b, a)) * x (b, a) -
          star (x (a, b)) * x (b, a) - star (x (b, a)) * x (a, b) := by
        intro a b; rw [← Complex.mul_conj, map_sub]; simp only [Complex.star_def]; ring
      push_cast; simp_rw [hnorm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym1, hsym2]; ring
    rw [heval]
    exact ofReal_nonneg_c (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _))
  have hphi_tr : (out Φ).trace = 1 := by
    simp only [out, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, Φ,
      Fintype.sum_prod_type]
    have hrow : ∀ a : Fin m,
        (∑ b : Fin m, (if a = b then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
          star (if a = b then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0)) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
      intro a; rw [Finset.sum_eq_single a]
      · simp only [ite_true]; exact hsq
      · intro b _ hb; simp [Ne.symm hb]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hm_pos.ne', Complex.ofReal_one]
  let q : ℝ := Q.trace.re
  let x : ℝ := (out Φ * Q).trace.re
  have h1 : (m : ℝ) * x ≤ q := by
    have htr := trace_mul_posSemidef_re_nonneg hPanti_psd hQ_pt
    rw [pt, partialTranspose_trace_mul, sub_mul, one_mul, trace_sub, ← hout_eq, Matrix.smul_mul, trace_smul] at htr
    simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at htr
    linarith
  have hx_ge1 : 1 ≤ x := by
    have htr := trace_mul_posSemidef_re_nonneg (out_psd Φ) hQ_phi
    have hphi_sq : out Φ * out Φ = out Φ := by
      ext p q
      simp only [Matrix.mul_apply, out, vecMulVec_apply, Pi.star_apply]
      have hnorm : (∑ r : Fin m × Fin m, star (Φ r) * Φ r) = 1 := by
        have : (∑ r : Fin m × Fin m, star (Φ r) * Φ r) = (out Φ).trace := by
          simp [out, Matrix.trace, vecMulVec_apply, mul_comm]
        rw [this, hphi_tr]
      calc ∑ r, Φ p * star (Φ r) * (Φ r * star (Φ q))
          = Φ p * star (Φ q) * ∑ r, star (Φ r) * Φ r := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        _ = Φ p * star (Φ q) := by rw [hnorm, mul_one]
    rw [mul_sub, hphi_sq, trace_sub, hphi_tr, Complex.sub_re, Complex.one_re] at htr
    linarith
  have h2 : ((m : ℝ) ^ 2 - 1) * α ≤ q - x := by
    have hproj : ((1 : M (Fin m × Fin m)) - out Φ).PosSemidef :=
      psd_le_one_of_trace_one (out_psd Φ) hphi_tr
    have htr := trace_mul_posSemidef_re_nonneg hproj hQ_floor
    have htr1 : (1 : M (Fin m × Fin m)).trace = (((m : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.trace, sq]
    rw [mul_sub, sub_mul, one_mul, Matrix.mul_smul, mul_one, trace_sub, trace_sub, trace_smul,
      trace_sub, htr1, hphi_tr, Complex.sub_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re] at htr
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hkey : ((m : ℝ) ^ 2 - 1) * (q - α) ≥ ((m : ℝ) ^ 2 - 2) * q + x := by nlinarith
  have hkey2 : ((m : ℝ) ^ 2 - 2) * q + x ≥ ((m : ℝ) ^ 2 - 2) * ((m : ℝ) * x) + x := by
    have : 0 ≤ (m : ℝ) ^ 2 - 2 := by nlinarith
    nlinarith
  have hkey3 : ((m : ℝ) ^ 2 - 2) * ((m : ℝ) * x) + x ≥
      ((m : ℝ) ^ 2 - 1) * ((m : ℝ) - 1 / ((m : ℝ) + 1)) := by
    have hid : ((m : ℝ) ^ 2 - 2) * (m : ℝ) + 1 = ((m : ℝ) ^ 2 - 1) * ((m : ℝ) - 1 / ((m : ℝ) + 1)) := by
      field_simp [hm1_pos.ne']; ring
    have hpos_c : 0 ≤ ((m : ℝ) ^ 2 - 2) * (m : ℝ) + 1 := by nlinarith
    nlinarith
  nlinarith

theorem antisymmetric_collapse_bound {m : ℕ} {A B : M (Fin m × Fin m)}
    (hA : A.PosSemidef) (_hB : B.PosSemidef)
    (hH : ((1 : M (Fin m × Fin m)) - (pt A + B)).PosSemidef)
    {i j : Fin m} (hij : i ≠ j) :
    let χ : Fin m × Fin m → ℂ := fun p => (if p = (i, j) then 1 else 0) - (if p = (j, i) then 1 else 0)
    let ψ : Fin m × Fin m → ℂ := fun p => (if p = (i, i) then 1 else 0) + (if p = (j, j) then 1 else 0)
    2 * ((star ψ ⬝ᵥ B *ᵥ ψ).re - 2) ≤ (star χ ⬝ᵥ A *ᵥ χ).re := by
  intro χ ψ
  have h1 : 0 ≤ (star ψ ⬝ᵥ ((1 : M (Fin m × Fin m)) - (pt A + B)) *ᵥ ψ).re :=
    (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg ψ)).1
  have hψ_norm : (star ψ ⬝ᵥ ψ).re = 2 := by
    have hcalc : star ψ ⬝ᵥ ψ = 2 := by
      simp only [dotProduct, Pi.star_apply, ψ, Fintype.sum_prod_type, Prod.mk.injEq]
      have hrow (a : Fin m) : (∑ b : Fin m,
          star ((if a = i ∧ b = i then (1 : ℂ) else 0) + (if a = j ∧ b = j then 1 else 0)) *
          ((if a = i ∧ b = i then 1 else 0) + (if a = j ∧ b = j then 1 else 0))) =
          (if a = i then 1 else 0) + (if a = j then 1 else 0) := by
        by_cases hai : a = i
        · subst hai; rw [Finset.sum_eq_single a]
          · simp [hij]
          · intro b _ hb; simp [hb, hij]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases haj : a = j
          · subst haj; rw [Finset.sum_eq_single a]
            · simp [hij.symm]
            · intro b _ hb; simp [hb, hij.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hai, haj]
      simp_rw [hrow, Finset.sum_add_distrib]
      norm_num
    rw [hcalc]; norm_num
  have hψ_ptA : (star ψ ⬝ᵥ pt A *ᵥ ψ).re = (A (i, i) (i, i)).re + (A (j, j) (j, j)).re + 2 * (A (i, j) (j, i)).re := by
    have hcalc : star ψ ⬝ᵥ pt A *ᵥ ψ = A (i, i) (i, i) + A (j, j) (j, j) + A (i, j) (j, i) + A (j, i) (i, j) := by
      have hmv (p : Fin m × Fin m) : (pt A *ᵥ ψ) p = pt A p (i, i) + pt A p (j, j) := by
        simp only [mulVec, dotProduct, ψ, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (i, i)]; · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (j, j)]; · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp only [dotProduct, hmv, Pi.star_apply, ψ, star_add, add_mul, Finset.sum_add_distrib]
      have s1 (r : Fin m × Fin m) (f : Fin m × Fin m → ℂ) :
          (∑ p : Fin m × Fin m, star (if p = r then (1 : ℂ) else 0) * f p) = f r := by
        rw [Finset.sum_eq_single r]; · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1 (i, i), s1 (j, j)]; simp only [pt, partialTranspose]; ring
    rw [hcalc]
    have hconj : (A (j, i) (i, j)).re = (A (i, j) (j, i)).re := by
      have h := hA.isHermitian.apply (j, i) (i, j)
      have := congrArg Complex.re h
      simpa [Complex.star_def] using this.symm
    simp only [Complex.add_re, hconj]; ring
  have hχ_A : (star χ ⬝ᵥ A *ᵥ χ).re = (A (i, j) (i, j)).re + (A (j, i) (j, i)).re - 2 * (A (i, j) (j, i)).re := by
    have hcalc : star χ ⬝ᵥ A *ᵥ χ = A (i, j) (i, j) + A (j, i) (j, i) - A (i, j) (j, i) - A (j, i) (i, j) := by
      have hmv (p : Fin m × Fin m) : (A *ᵥ χ) p = A p (i, j) - A p (j, i) := by
        simp only [mulVec, dotProduct, χ, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single (i, j)]; · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (j, i)]; · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp only [dotProduct, hmv, Pi.star_apply, χ, star_sub, sub_mul, Finset.sum_sub_distrib]
      have s1 (r : Fin m × Fin m) (f : Fin m × Fin m → ℂ) :
          (∑ p : Fin m × Fin m, star (if p = r then (1 : ℂ) else 0) * f p) = f r := by
        rw [Finset.sum_eq_single r]; · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1 (i, j), s1 (j, i)]; ring
    rw [hcalc]
    have hconj : (A (j, i) (i, j)).re = (A (i, j) (j, i)).re := by
      have h := hA.isHermitian.apply (j, i) (i, j)
      have := congrArg Complex.re h
      simpa [Complex.star_def] using this.symm
    simp only [Complex.sub_re, Complex.add_re, hconj]; ring
  have hχp_A : 0 ≤ (A (i, j) (i, j)).re + (A (j, i) (j, i)).re + 2 * (A (i, j) (j, i)).re := by
    let χp : Fin m × Fin m → ℂ := fun p => (if p = (i, j) then 1 else 0) + (if p = (j, i) then 1 else 0)
    have hp := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg χp)).1
    have hcalc : star χp ⬝ᵥ A *ᵥ χp = A (i, j) (i, j) + A (j, i) (j, i) + A (i, j) (j, i) + A (j, i) (i, j) := by
      have hmv (p : Fin m × Fin m) : (A *ᵥ χp) p = A p (i, j) + A p (j, i) := by
        simp only [mulVec, dotProduct, χp, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (i, j)]; · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (j, i)]; · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp only [dotProduct, hmv, Pi.star_apply, χp, star_add, add_mul, Finset.sum_add_distrib]
      have s1 (r : Fin m × Fin m) (f : Fin m × Fin m → ℂ) :
          (∑ p : Fin m × Fin m, star (if p = r then (1 : ℂ) else 0) * f p) = f r := by
        rw [Finset.sum_eq_single r]; · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1 (i, j), s1 (j, i)]; ring
    rw [hcalc] at hp
    have hconj : (A (j, i) (i, j)).re = (A (i, j) (j, i)).re := by
      have h := hA.isHermitian.apply (j, i) (i, j)
      have := congrArg Complex.re h
      simpa [Complex.star_def] using this.symm
    simp only [Complex.add_re, hconj] at hp; linarith
  have hAii : 0 ≤ (A (i, i) (i, i)).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := (i, i)))).1
  have hAjj : 0 ≤ (A (j, j) (j, j)).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := (j, j)))).1
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    Complex.sub_re, Complex.add_re, hψ_norm, hψ_ptA] at h1
  linarith

/-! ### Part 5: Sharp Quadratic Universal Bound `c(m, m) ≤ (m - 1) + t_m^2` via Real Hahn–Banach -/

lemma real_posSemidef_isClosed (m : ℕ) :
    IsClosed {M : Fin m → Fin m → ℝ | Matrix.PosSemidef (Matrix.of M)} := by
  have heq : {M : Fin m → Fin m → ℝ | Matrix.PosSemidef (Matrix.of M)} =
      (⋂ i : Fin m, ⋂ j : Fin m, {M : Fin m → Fin m → ℝ | M j i = M i j}) ∩
      (⋂ v : Fin m → ℝ, {M : Fin m → Fin m → ℝ | 0 ≤ v ⬝ᵥ (Matrix.of M) *ᵥ v}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
    constructor
    · rintro ⟨hH, hpos⟩
      exact ⟨fun i j => congrFun (congrFun hH i) j, hpos⟩
    · rintro ⟨hH, hpos⟩
      exact ⟨Matrix.ext fun i j => hH i j, hpos⟩
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun v => ?_
    have hcont : Continuous (fun M : Fin m → Fin m → ℝ => v ⬝ᵥ (Matrix.of M) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      fun_prop
    exact isClosed_le continuous_const hcont

def isoDiagSet (m : ℕ) (C : ℝ) : Set (Fin m → Fin m → ℝ) :=
  {M | ∃ (α : ℝ) (p : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ),
    0 ≤ α ∧ (∀ i, 0 ≤ p i) ∧ A.PosSemidef ∧
    ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α + ∑ i : Fin m, p i ≤ C ∧
    (α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
      Matrix.diagonal p - A : Matrix (Fin m) (Fin m) ℝ) = Matrix.of M}

lemma isoDiagSet_convex (m : ℕ) (C : ℝ) : Convex ℝ (isoDiagSet m C) := by
  rintro M₁ ⟨α₁, p₁, A₁, hα₁, hp₁, hA₁, hc₁, hEq₁⟩
    M₂ ⟨α₂, p₂, A₂, hα₂, hp₂, hA₂, hc₂, hEq₂⟩ a b ha hb hab
  refine ⟨a * α₁ + b * α₂, fun i => a * p₁ i + b * p₂ i, a • A₁ + b • A₂,
    add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
    fun i => add_nonneg (mul_nonneg ha (hp₁ i)) (mul_nonneg hb (hp₂ i)),
    (hA₁.smul ha).add (hA₂.smul hb), ?_, ?_⟩
  · have hsum : ∑ i : Fin m, (a * p₁ i + b * p₂ i) =
        a * ∑ i : Fin m, p₁ i + b * ∑ i : Fin m, p₂ i := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left hc₁ ha
    have h2 := mul_le_mul_of_nonneg_left hc₂ hb
    have hC_eq : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
    linarith
  · ext i j
    have h1 := congrFun (congrFun hEq₁ i) j
    have h2 := congrFun (congrFun hEq₂ i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
    rw [← h1, ← h2]
    by_cases hij : i = j <;> simp [hij] <;> ring

lemma isoDiagSet_isClosed {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (_hC : 0 ≤ C) :
    IsClosed (isoDiagSet m C) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hK_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith
  let P : Set (ℝ × (Fin m → ℝ)) :=
    {q | 0 ≤ q.1 ∧ (∀ i, 0 ≤ q.2 i) ∧ ((m : ℝ) ^ 2 + (m : ℝ) - 1) * q.1 + ∑ i : Fin m, q.2 i ≤ C}
  have hP_closed : IsClosed P := by
    have h1 : IsClosed {q : ℝ × (Fin m → ℝ) | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {q : ℝ × (Fin m → ℝ) | ∀ i : Fin m, 0 ≤ q.2 i} := by
      have : {q : ℝ × (Fin m → ℝ) | ∀ i : Fin m, 0 ≤ q.2 i} =
          ⋂ i : Fin m, {q : ℝ × (Fin m → ℝ) | 0 ≤ q.2 i} := by ext q; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
    have h3 : IsClosed {q : ℝ × (Fin m → ℝ) |
        ((m : ℝ) ^ 2 + (m : ℝ) - 1) * q.1 + ∑ i : Fin m, q.2 i ≤ C} :=
      isClosed_le (by fun_prop) continuous_const
    have hP_eq : P = ({q : ℝ × (Fin m → ℝ) | 0 ≤ q.1} ∩ {q : ℝ × (Fin m → ℝ) | ∀ i : Fin m, 0 ≤ q.2 i}) ∩
        {q : ℝ × (Fin m → ℝ) | ((m : ℝ) ^ 2 + (m : ℝ) - 1) * q.1 + ∑ i : Fin m, q.2 i ≤ C} := by
      ext q; simp [P, and_assoc]
    rw [hP_eq]
    exact (h1.inter h2).inter h3
  have hP_compact : IsCompact P := by
    let Box : Set (ℝ × (Fin m → ℝ)) :=
      Set.Icc (0 : ℝ) C ×ˢ Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) C
    have hBox : IsCompact Box := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hBox.of_isClosed_subset hP_closed ?_
    rintro ⟨α, p⟩ ⟨hα, hp, hc⟩
    have hsum_nn : 0 ≤ ∑ i : Fin m, p i := Finset.sum_nonneg fun i _ => hp i
    refine ⟨⟨hα, by nlinarith⟩, fun i _ => ⟨hp i, ?_⟩⟩
    have hle : p i ≤ ∑ j : Fin m, p j := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    nlinarith
  refine IsSeqClosed.isClosed fun Mseq M hmem hlim => ?_
  choose αseq pseq Aseq hα hP_nn hA hc hEq using hmem
  let qseq : ℕ → ℝ × (Fin m → ℝ) := fun n => (αseq n, pseq n)
  obtain ⟨⟨α, p⟩, ⟨hα_l, hp_l, hc_l⟩, φ, hφ_mono, hq_lim⟩ :=
    hP_compact.tendsto_subseq (x := qseq) (fun n => ⟨hα n, hP_nn n, hc n⟩)
  have hα_lim : Filter.Tendsto (αseq ∘ φ) Filter.atTop (nhds α) :=
    (continuous_fst.tendsto _).comp hq_lim
  have hp_lim : Filter.Tendsto (pseq ∘ φ) Filter.atTop (nhds p) :=
    (continuous_snd.tendsto _).comp hq_lim
  have hM_lim : Filter.Tendsto (Mseq ∘ φ) Filter.atTop (nhds M) :=
    hlim.comp hφ_mono.tendsto_atTop
  let build : (ℝ × (Fin m → ℝ)) × (Fin m → Fin m → ℝ) → (Fin m → Fin m → ℝ) :=
    fun ⟨⟨a, pv⟩, X⟩ i j =>
      a * ((if i = j then (1 : ℝ) else 0) + 1) + (if i = j then pv i else 0) - X i j
  have hbuild_cont : Continuous build := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · simp only [build, hij, ite_true]
      have h1 : Continuous (fun z : (ℝ × (Fin m → ℝ)) × (Fin m → Fin m → ℝ) => z.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun z : (ℝ × (Fin m → ℝ)) × (Fin m → Fin m → ℝ) => z.1.2 j) :=
        (continuous_apply j).comp (continuous_snd.comp continuous_fst)
      have h3 : Continuous (fun z : (ℝ × (Fin m → ℝ)) × (Fin m → Fin m → ℝ) => z.2 j j) :=
        (continuous_apply j).comp ((continuous_apply j).comp continuous_snd)
      fun_prop
    · simp only [build, hij, ite_false]
      have h1 : Continuous (fun z : (ℝ × (Fin m → ℝ)) × (Fin m → Fin m → ℝ) => z.1.1) :=
        continuous_fst.comp continuous_fst
      have h3 : Continuous (fun z : (ℝ × (Fin m → ℝ)) × (Fin m → Fin m → ℝ) => z.2 i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
      fun_prop
  have hA_lim : Filter.Tendsto (fun n => build ((qseq (φ n)), Mseq (φ n)))
      Filter.atTop (nhds (build ((α, p), M))) :=
    (hbuild_cont.tendsto _).comp (hq_lim.prodMk_nhds hM_lim)
  have hA_mem : ∀ n, Matrix.PosSemidef (Matrix.of (build ((qseq (φ n)), Mseq (φ n)))) := by
    intro n
    have heq : Matrix.of (build ((qseq (φ n)), Mseq (φ n))) = Aseq (φ n) := by
      ext i j
      have h1 := congrFun (congrFun (hEq (φ n)) i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul] at h1
      simp only [Matrix.of_apply, build, qseq]; linarith
    rw [heq]; exact hA (φ n)
  have hA_psd : Matrix.PosSemidef (Matrix.of (build ((α, p), M))) :=
    (real_posSemidef_isClosed m).mem_of_tendsto hA_lim (Filter.Eventually.of_forall hA_mem)
  refine ⟨α, p, Matrix.of (build ((α, p), M)), hα_l, hp_l, hA_psd, hc_l, ?_⟩
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, build]
  ring

theorem exists_iso_diag_domination_sharp {m : ℕ} (hm : 2 ≤ m) {s : Fin m → ℝ}
    (hs_nn : ∀ i, 0 ≤ s i) (hs_unit : ∑ i : Fin m, s i ^ 2 = 1) :
    ∃ (α : ℝ) (p : Fin m → ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ p i) ∧
      ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α + ∑ i : Fin m, p i ≤ squareBound m ∧
      (α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
        Matrix.diagonal p - vecMulVec s s).PosSemidef := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let C : ℝ := squareBound m
  have hC_pos : 0 < C := by linarith [squareBound_gt_sub_one hm]
  have hmem : (vecMulVec s s : Fin m → Fin m → ℝ) ∈ isoDiagSet m C := by
    by_contra hnot
    obtain ⟨f, u, hfu, huS⟩ :=
      geometric_hahn_banach_closed_point (isoDiagSet_convex m C)
        (isoDiagSet_isClosed hm hC_pos.le) hnot
    let Emat (i j : Fin m) : Fin m → Fin m → ℝ := fun r c => if r = i ∧ c = j then 1 else 0
    let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i => f (Emat i j)
    have hf_eq (M : Matrix (Fin m) (Fin m) ℝ) : f M = (W * M).trace := by
      have hdecomp : (M : Fin m → Fin m → ℝ) =
          ∑ i : Fin m, ∑ j : Fin m, (M i j) • Emat i j := by
        funext r c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Emat]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, W, Matrix.of_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    let Z : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (W + Wᵀ)
    have hZ_sym : Zᵀ = Z := by
      ext i j; simp [Z, add_comm]
    have hf_sym {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M) : f M = (Z * M).trace := by
      have h1 : (Wᵀ * M).trace = (W * M).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
          Matrix.trace_mul_comm]
      rw [hf_eq]
      dsimp [Z]
      rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, h1, smul_eq_mul]
      ring
    have h0_mem : (0 : Fin m → Fin m → ℝ) ∈ isoDiagSet m C := by
      refine ⟨0, fun _ => 0, 0, le_rfl, fun _ => le_rfl, Matrix.PosSemidef.zero, by simpa using hC_pos.le, ?_⟩
      ext i j; simp
    have hu_pos : 0 < u := by
      have h := hfu _ h0_mem
      rw [map_zero] at h; exact h
    have hZ_psd : Z.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hZ_sym, fun v => ?_⟩
      simp only [star_trivial]
      by_contra hneg
      push Not at hneg
      let val : ℝ := -(v ⬝ᵥ Z *ᵥ v)
      have hval_pos : 0 < val := by linarith
      let r : ℝ := (u + 1) / val
      have hr_nn : 0 ≤ r := div_nonneg (by linarith) hval_pos.le
      let A₀ : Matrix (Fin m) (Fin m) ℝ := r • vecMulVec v v
      have hA₀_psd : A₀.PosSemidef := (posSemidef_vecMulVec_self_star v).smul hr_nn
      have hA₀_mem : ((-A₀ : Matrix (Fin m) (Fin m) ℝ) : Fin m → Fin m → ℝ) ∈ isoDiagSet m C := by
        refine ⟨0, fun _ => 0, A₀, le_rfl, fun _ => le_rfl, hA₀_psd, by simpa using hC_pos.le, ?_⟩
        ext i j; simp; rfl
      have hlt := hfu _ hA₀_mem
      have hsymA : (-A₀)ᵀ = -A₀ := by
        ext i j; simp [A₀, vecMulVec_apply, mul_comm]
      have heval : f (-A₀) = r * val := by
        rw [hf_sym hsymA]
        have htr : (Z * (-A₀)).trace = -(r * (v ⬝ᵥ Z *ᵥ v)) := by
          have htr1 : (Z * vecMulVec v v).trace = v ⬝ᵥ Z *ᵥ v := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
              dotProduct, mulVec, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; ring
          rw [show (-A₀ : Matrix (Fin m) (Fin m) ℝ) = (-r) • vecMulVec v v by ext i j; simp [A₀],
            Matrix.mul_smul, trace_smul, htr1, smul_eq_mul]; ring
        rw [htr]; dsimp [val]; ring
      rw [heval] at hlt
      have hrval : r * val = u + 1 := div_mul_cancel₀ _ hval_pos.ne'
      linarith
    let Z' : Matrix (Fin m) (Fin m) ℝ := (C / u) • Z
    have hZ'_psd : Z'.PosSemidef := hZ_psd.smul (div_nonneg hC_pos.le hu_pos.le)
    have hZ'_diag : ∀ i : Fin m, Z' i i ≤ 1 := by
      intro i
      let p : Fin m → ℝ := Pi.single i C
      have hmem_i : (Matrix.diagonal p : Fin m → Fin m → ℝ) ∈ isoDiagSet m C := by
        refine ⟨0, p, 0, le_rfl, fun j => by
          by_cases hji : j = i
          · subst hji; simp [p, hC_pos.le]
          · simp [p, hji],
          Matrix.PosSemidef.zero, ?_, ?_⟩
        · simp [p]
        · ext a b; simp; rfl
      have hlt := hfu _ hmem_i
      have hsym_i : (Matrix.diagonal p)ᵀ = Matrix.diagonal p := Matrix.diagonal_transpose p
      rw [hf_sym hsym_i] at hlt
      have htr_i : (Z * Matrix.diagonal p).trace = C * Z i i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, p, Pi.single_apply]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      rw [htr_i] at hlt
      change (C / u) * Z i i ≤ 1
      rw [div_mul_eq_mul_div, div_le_one hu_pos]; linarith
    have hZ'_sum : Z'.trace + ∑ i : Fin m, ∑ j : Fin m, Z' i j ≤ (m : ℝ) ^ 2 + (m : ℝ) - 1 := by
      let K : ℝ := (m : ℝ) ^ 2 + (m : ℝ) - 1
      have hK_pos : 0 < K := by dsimp [K]; nlinarith
      let α : ℝ := C / K
      have hα_nn : 0 ≤ α := div_nonneg hC_pos.le hK_pos.le
      let M_iso : Matrix (Fin m) (Fin m) ℝ :=
        α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ))
      have hmem_iso : (M_iso : Fin m → Fin m → ℝ) ∈ isoDiagSet m C := by
        refine ⟨α, fun _ => 0, 0, hα_nn, fun _ => le_rfl, Matrix.PosSemidef.zero, ?_, ?_⟩
        · simp only [Finset.sum_const_zero, add_zero]
          change K * (C / K) ≤ C
          rw [mul_div_cancel₀ _ hK_pos.ne']
        · simp only [Matrix.diagonal_zero, add_zero, sub_zero]; rfl
      have hlt := hfu _ hmem_iso
      have hsym_iso : M_isoᵀ = M_iso := by
        ext a b; simp [M_iso, Matrix.one_apply, eq_comm]
      rw [hf_sym hsym_iso] at hlt
      have htr_iso : (Z * M_iso).trace = α * (Z.trace + ∑ i : Fin m, ∑ j : Fin m, Z i j) := by
        dsimp [M_iso]
        rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, trace_smul, trace_add, smul_eq_mul]
        congr 2
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, mul_one]
      rw [htr_iso] at hlt
      have hscale : Z'.trace + ∑ i : Fin m, ∑ j : Fin m, Z' i j =
          (C / u) * (Z.trace + ∑ i : Fin m, ∑ j : Fin m, Z i j) := by
        simp only [Z', trace_smul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
      rw [hscale]
      have h1 : C * (Z.trace + ∑ i : Fin m, ∑ j : Fin m, Z i j) < u * K := by
        have hlt' : C * (Z.trace + ∑ i : Fin m, ∑ j : Fin m, Z i j) / K < u := by
          simpa [α, div_mul_eq_mul_div] using hlt
        exact (div_lt_iff₀ hK_pos).mp hlt'
      have h2 : (C / u) * (Z.trace + ∑ i : Fin m, ∑ j : Fin m, Z i j) < K := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hu_pos]; linarith
      exact h2.le
    have hdb := real_dual_bound hm hZ'_psd hZ'_diag hZ'_sum hs_nn hs_unit
    have hsym_s : (vecMulVec s s)ᵀ = vecMulVec s s := by
      ext i j; simp [vecMulVec_apply, mul_comm]
    rw [hf_sym hsym_s] at huS
    have htr_s : (Z * vecMulVec s s).trace = s ⬝ᵥ Z *ᵥ s := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
        dotProduct, mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [htr_s] at huS
    have hsZ' : s ⬝ᵥ Z' *ᵥ s = (C / u) * (s ⬝ᵥ Z *ᵥ s) := by
      simp only [Z', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsZ'] at hdb
    have hgt : C < (C / u) * (s ⬝ᵥ Z *ᵥ s) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hu_pos]
      nlinarith
    linarith
  obtain ⟨α, p, A, hα, hp, hA, hc, hEq⟩ := hmem
  refine ⟨α, p, hα, hp, hc, ?_⟩
  have hdiff : α • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
      Matrix.diagonal p - vecMulVec s s = A := by
    ext i j
    have h1 := congrFun (congrFun hEq i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul] at h1 ⊢
    change (α * ((if i = j then 1 else 0) + 1) + if i = j then p i else 0) - A i j = vecMulVec s s i j at h1
    linarith
  rw [hdiff]; exact hA

theorem rank_one_ppt_floor_repair_sharp {m : ℕ} (hm : 2 ≤ m) {v : Fin m × Fin m → ℂ}
    (hv : star v ⬝ᵥ v = 1) :
    ∃ (Q : M (Fin m × Fin m)) (α : ℝ),
      0 ≤ α ∧ Q.PosSemidef ∧ (pt Q).PosSemidef ∧ (Q - out v).PosSemidef ∧
      (Q - α • (1 : M (Fin m × Fin m))).PosSemidef ∧
      Q.trace.re - α ≤ squareBound m :=
  rank_one_ppt_floor_repair_of_dom hm (squareBound_gt_sub_one hm)
    (fun hs_nn hs_unit => exists_iso_diag_domination_sharp hm hs_nn hs_unit) hv

theorem square_universal_upper_sharp {m : ℕ} (hm : 2 ≤ m) {R : M (Fin m × Fin m)} (hr : state R) :
    opt R ≤ squareBound m * neg R ∧ (0 < neg R → opt R < squareBound m * neg R) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact square_universal_upper_of_rank_one hm (by linarith [squareBound_gt_sub_one hm])
    (fun hv => rank_one_ppt_floor_repair_sharp hm hv) hr

theorem square_sharpConstant_sharp_separation {m : ℕ} (hm : 2 ≤ m) :
    sharpConstant m m ≤ squareBound m ∧ squareBound m < (m : ℝ) := by
  refine ⟨?_, squareBound_lt_dim hm⟩
  unfold sharpConstant
  let S : Set ℝ := {r : ℝ | ∃ R : M (Fin m × Fin m), state R ∧ 0 < neg R ∧ r = opt R / neg R}
  change sSup S ≤ squareBound m
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨R, hR, hpos, rfl⟩
    exact (div_le_iff₀ hpos).mpr (square_universal_upper_sharp hm hR).1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [squareBound_gt_sub_one hm]

theorem squareBound_four_lt : squareBound 4 < 3807 / 1000 := by
  rw [squareBound_four]
  have h : (47954 / 10000 : ℝ) < Real.sqrt 23 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47954 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem square_sharpConstant_three_sharp :
    sharpConstant 3 3 ≤ 13 / 2 - Real.sqrt 14 ∧ sharpConstant 3 3 < 2759 / 1000 := by
  obtain ⟨h1, _⟩ := square_sharpConstant_sharp_separation (m := 3) (by norm_num)
  have hlt := lt_of_le_of_lt h1 squareBound_three_lt
  rw [squareBound_three] at h1
  exact ⟨h1, hlt⟩

theorem square_sharpConstant_four_sharp :
    sharpConstant 4 4 ≤ 11 - 3 / 2 * Real.sqrt 23 ∧ sharpConstant 4 4 < 3807 / 1000 := by
  obtain ⟨h1, _⟩ := square_sharpConstant_sharp_separation (m := 4) (by norm_num)
  have hlt := lt_of_le_of_lt h1 squareBound_four_lt
  rw [squareBound_four] at h1
  exact ⟨h1, hlt⟩

/-! ### Part 6: Generalized Positive Binegativity (GPB) & Exact Two-Vector Spectral Reduction -/

/-- Canonical spectral positive and negative parts of `pt R`. -/
def ptPosPart (R : M (I × J)) (hr : state R) : M (I × J) :=
  let hx := partialTranspose_isHermitian hr.1.isHermitian
  ∑ k : I × J, max (hx.eigenvalues k) 0 • out (fun p => (hx.eigenvectorUnitary : M (I × J)) p k)

def ptNegPart (R : M (I × J)) (hr : state R) : M (I × J) :=
  let hx := partialTranspose_isHermitian hr.1.isHermitian
  ∑ k : I × J, max (-hx.eigenvalues k) 0 • out (fun p => (hx.eigenvectorUnitary : M (I × J)) p k)

lemma ptParts_spec {R : M (I × J)} (hr : state R) :
    (ptPosPart R hr).PosSemidef ∧ (ptNegPart R hr).PosSemidef ∧
    ptPosPart R hr - ptNegPart R hr = pt R ∧
    (ptNegPart R hr).trace.re = neg R ∧
    (ptPosPart R hr).trace.re = 1 + neg R ∧
    0 ≤ neg R := by
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by dsimp [X]; rw [partialTranspose_trace]; exact hr.2
  obtain ⟨hsp, horth⟩ := hermitian_spectral_sum hx
  let e : I × J → (I × J → ℂ) := fun k p => (hx.eigenvectorUnitary : M (I × J)) p k
  let μ : I × J → ℝ := hx.eigenvalues
  let Xp := ptPosPart R hr
  let Y := ptNegPart R hr
  have hXp_psd : Xp.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ => (out_psd _).smul (le_max_right _ _)
  have hY_psd : Y.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ => (out_psd _).smul (le_max_right _ _)
  have hsplit : Xp - Y = X := by
    rw [hsp]; dsimp [Xp, Y, ptPosPart, ptNegPart]; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hsub : max (hx.eigenvalues k) 0 - max (-hx.eigenvalues k) 0 = hx.eigenvalues k := by
      by_cases h : 0 ≤ hx.eigenvalues k
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · push Not at h; rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, ← sub_mul,
      ← Complex.ofReal_sub, hsub]
  have hout_mul (k l : I × J) : out (e k) * out (e l) = if k = l then out (e k) else 0 := by
    ext p q
    simp only [Matrix.mul_apply, out, vecMulVec_apply, Pi.star_apply]
    have h1 : (∑ r, e k p * star (e k r) * (e l r * star (e l q))) =
        e k p * star (e l q) * (star (e k) ⬝ᵥ e l) := by
      rw [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      simp only [Pi.star_apply]; ring
    rw [h1, horth k l]
    by_cases hkl : k = l
    · subst hkl; simp [vecMulVec_apply]
    · simp [hkl]
  have hXpY_sq : (Xp + Y) * (Xp + Y) = X * X := by
    have hB : Xp + Y = ∑ k, |μ k| • out (e k) := by
      dsimp [Xp, Y, ptPosPart, ptNegPart, e, μ]; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      have ha : max (hx.eigenvalues k) 0 + max (-hx.eigenvalues k) 0 = |hx.eigenvalues k| := by
        by_cases h : 0 ≤ hx.eigenvalues k
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
        · push Not at h; rw [max_eq_right h.le, max_eq_left (by linarith), abs_of_neg h]; ring
      rw [← add_smul, ha]
    have hsq_sum (c : I × J → ℝ) :
        (∑ k, c k • out (e k)) * (∑ l, c l • out (e l)) = ∑ k, (c k ^ 2) • out (e k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · rw [Matrix.smul_mul, Matrix.mul_smul, hout_mul]; simp only [ite_true, smul_smul, sq]
      · intro l _ hlk; rw [Matrix.smul_mul, Matrix.mul_smul, hout_mul]; simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    rw [hB, hsq_sum]
    have hX_real : X = ∑ k, (μ k) • out (e k) := by
      rw [hsp]; apply Finset.sum_congr rfl; intro k _; ext p q; simp [Complex.real_smul, μ, e]
    rw [hX_real, hsq_sum]
    apply Finset.sum_congr rfl; intro k _; rw [sq_abs]
  have htnX : tn X = (Xp + Y).trace.re := tn_eq_of_psd_sq hx (hXp_psd.add hY_psd) hXpY_sq
  have hY_tr : Y.trace.re = neg R := by
    have h1 := congrArg (fun M : M (I × J) => M.trace.re) hsplit
    rw [trace_sub, Complex.sub_re, tx, Complex.one_re] at h1
    rw [trace_add, Complex.add_re] at htnX
    unfold neg; dsimp only [X] at htnX h1; linarith
  have hXp_tr : Xp.trace.re = 1 + neg R := by
    have h1 := congrArg (fun M : M (I × J) => M.trace.re) hsplit
    rw [trace_sub, Complex.sub_re, tx, Complex.one_re, hY_tr] at h1; linarith
  have hN_nn : 0 ≤ neg R := by rw [← hY_tr]; exact (Complex.nonneg_iff.mp hY_psd.trace_nonneg).1
  exact ⟨hXp_psd, hY_psd, hsplit, hY_tr, hXp_tr, hN_nn⟩

/-- For any rank-1 bipartite operator `out v` with `pt (out v) ≤ 1`, its partial transpose
automatically satisfies `-1 ≤ pt (out v)` across arbitrary finite bipartite dimensions `I × J`. -/
lemma rank_one_pt_ge_neg_one {v : I × J → ℂ}
    (hle : ((1 : M (I × J)) - pt (out v)).PosSemidef) :
    ((1 : M (I × J)) + pt (out v)).PosSemidef := by
  let K : Matrix I J ℂ := Matrix.of fun i j => v (i, j)
  have hsq : pt (out v) * pt (out v) = (K * Kᴴ) ⊗ₖ (Kᴴ * K) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [pt, partialTranspose, out, vecMulVec_apply, Pi.star_apply, K,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    ring
  have hquad (a : I → ℂ) (b : J → ℂ) :
      0 ≤ ((star a ⬝ᵥ a) * (star b ⬝ᵥ b) - (star a ⬝ᵥ K *ᵥ b) * (star b ⬝ᵥ Kᴴ *ᵥ a)).re := by
    let w : I × J → ℂ := fun p => a p.1 * b p.2
    have h0 := (Complex.nonneg_iff.mp (hle.dotProduct_mulVec_nonneg w)).1
    have h1 : star w ⬝ᵥ w = (star a ⬝ᵥ a) * (star b ⬝ᵥ b) := by
      simp only [dotProduct, Pi.star_apply, w, star_mul', Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have h2 : star w ⬝ᵥ pt (out v) *ᵥ w = (star a ⬝ᵥ K *ᵥ b) * (star b ⬝ᵥ Kᴴ *ᵥ a) := by
      have hL : star w ⬝ᵥ pt (out v) *ᵥ w =
          ∑ i : I, ∑ j : J, ∑ k : I, ∑ l : J,
            star (a i) * star (b j) * v (i, l) * star (v (k, j)) * a k * b l := by
        simp only [dotProduct, mulVec, Pi.star_apply, w, pt, partialTranspose, out,
          vecMulVec_apply, star_mul', Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro l _; ring
      have hR : (star a ⬝ᵥ K *ᵥ b) * (star b ⬝ᵥ Kᴴ *ᵥ a) =
          ∑ i : I, ∑ j : J, ∑ k : I, ∑ l : J,
            star (a i) * star (b j) * v (i, l) * star (v (k, j)) * a k * b l := by
        simp only [dotProduct, mulVec, Pi.star_apply, K, Matrix.of_apply,
          Matrix.conjTranspose_apply]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; ring
      exact hL.trans hR.symm
    rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, h1, h2] at h0
    exact h0
  have hKKh : ((1 : M I) - K * Kᴴ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub (posSemidef_self_mul_conjTranspose K).isHermitian, fun a => ?_⟩
    let b : J → ℂ := Kᴴ *ᵥ a
    have hnorm_a : star a ⬝ᵥ a = ((∑ i : I, Complex.normSq (a i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      push_cast; rfl
    have hnorm_b : star b ⬝ᵥ b = ((∑ j : J, Complex.normSq (b j) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      push_cast; rfl
    have hba : star a ⬝ᵥ K *ᵥ b = star b ⬝ᵥ b := by
      have h1 : star a ⬝ᵥ K *ᵥ b = ∑ j : J, (∑ i : I, star (a i) * K i j) * b j := by
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1]
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl; intro j _; congr 1
      simp only [b, mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      apply Finset.sum_congr rfl; intro i _; ring
    have hbb : star b ⬝ᵥ Kᴴ *ᵥ a = star b ⬝ᵥ b := rfl
    have hdiff : star a ⬝ᵥ ((1 : M I) - K * Kᴴ) *ᵥ a =
        (((∑ i : I, Complex.normSq (a i)) - (∑ j : J, Complex.normSq (b j)) : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        show Kᴴ *ᵥ a = b from rfl, hba, hnorm_a, hnorm_b]; push_cast; rfl
    rw [hdiff]
    apply ofReal_nonneg_c
    have hq := hquad a b
    rw [hba, hbb, hnorm_a, hnorm_b] at hq
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hq
    have hna_nn : 0 ≤ ∑ i : I, Complex.normSq (a i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hnb_nn : 0 ≤ ∑ j : J, Complex.normSq (b j) := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    by_cases h0 : ∑ j : J, Complex.normSq (b j) = 0
    · linarith
    · have hpos : 0 < ∑ j : J, Complex.normSq (b j) := lt_of_le_of_ne hnb_nn (Ne.symm h0)
      nlinarith
  have hKhK : ((1 : M J) - Kᴴ * K).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub (posSemidef_conjTranspose_mul_self K).isHermitian, fun b => ?_⟩
    let a : I → ℂ := K *ᵥ b
    have hnorm_a : star a ⬝ᵥ a = ((∑ i : I, Complex.normSq (a i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      push_cast; rfl
    have hnorm_b : star b ⬝ᵥ b = ((∑ j : J, Complex.normSq (b j) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      push_cast; rfl
    have hab : star b ⬝ᵥ Kᴴ *ᵥ a = star a ⬝ᵥ a := by
      have h1 : star b ⬝ᵥ Kᴴ *ᵥ a = ∑ i : I, (∑ j : J, star (b j) * star (K i j)) * a i := by
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h1]
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl; intro i _; congr 1
      simp only [a, mulVec, dotProduct, star_sum, star_mul']
      apply Finset.sum_congr rfl; intro j _; ring
    have haa : star a ⬝ᵥ K *ᵥ b = star a ⬝ᵥ a := rfl
    have hdiff : star b ⬝ᵥ ((1 : M J) - Kᴴ * K) *ᵥ b =
        (((∑ j : J, Complex.normSq (b j)) - (∑ i : I, Complex.normSq (a i)) : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        show K *ᵥ b = a from rfl, hab, hnorm_a, hnorm_b]; push_cast; rfl
    rw [hdiff]
    apply ofReal_nonneg_c
    have hq := hquad a b
    rw [haa, hab, hnorm_a, hnorm_b] at hq
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hq
    have hna_nn : 0 ≤ ∑ i : I, Complex.normSq (a i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hnb_nn : 0 ≤ ∑ j : J, Complex.normSq (b j) := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    by_cases h0 : ∑ i : I, Complex.normSq (a i) = 0
    · linarith
    · have hpos : 0 < ∑ i : I, Complex.normSq (a i) := lt_of_le_of_ne hna_nn (Ne.symm h0)
      nlinarith
  have h1_sub_sq : ((1 : M (I × J)) - pt (out v) * pt (out v)).PosSemidef := by
    have heq : (1 : M (I × J)) - pt (out v) * pt (out v) =
        (1 : M I) ⊗ₖ ((1 : M J) - Kᴴ * K) + ((1 : M I) - K * Kᴴ) ⊗ₖ (Kᴴ * K) := by
      rw [hsq, ← one_kronecker_one]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
      ring
    rw [heq]
    exact (Matrix.PosSemidef.one.kronecker hKhK).add
      (hKKh.kronecker (posSemidef_conjTranspose_mul_self K))
  have hH_herm : (pt (out v)).IsHermitian := partialTranspose_isHermitian (out_psd v).isHermitian
  have hsq_pos : (((1 : M (I × J)) + pt (out v)) * ((1 : M (I × J)) + pt (out v))).PosSemidef := by
    have hh : ((1 : M (I × J)) + pt (out v))ᴴ = (1 : M (I × J)) + pt (out v) :=
      (Matrix.isHermitian_one.add hH_herm).eq
    rw [show ((1 : M (I × J)) + pt (out v)) * ((1 : M (I × J)) + pt (out v)) =
        ((1 : M (I × J)) + pt (out v))ᴴ * ((1 : M (I × J)) + pt (out v)) by rw [hh]]
    exact posSemidef_conjTranspose_mul_self _
  have hid : (1 : M (I × J)) + pt (out v) =
      (1 / 2 : ℝ) • (((1 : M (I × J)) - pt (out v) * pt (out v)) +
        ((1 : M (I × J)) + pt (out v)) * ((1 : M (I × J)) + pt (out v))) := by
    have hmul : (((1 : M (I × J)) + pt (out v)) * ((1 : M (I × J)) + pt (out v))) =
        (1 : M (I × J)) + pt (out v) + pt (out v) + pt (out v) * pt (out v) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]; abel
    rw [hmul]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul]
    push_cast; ring
  rw [hid]
  exact (h1_sub_sq.add hsq_pos).smul (by norm_num)

/-- Universal Rank-1 GPB Theorem (all finite dimensions `I × J`, including rectangular):
every rank-1 operator `A = |v⟩⟨v|` with `pt A ≤ 1` satisfies `-Re Tr(A * pt(X_+)) ≤ neg R`. -/
theorem gpb_rank_one_universal {R : M (I × J)} (hr : state R) {v : I × J → ℂ}
    (hle : ((1 : M (I × J)) - pt (out v)).PosSemidef) :
    -(out v * pt (ptPosPart R hr)).trace.re ≤ neg R := by
  obtain ⟨_, hY_psd, hsplit, hY_tr, _, _⟩ := ptParts_spec hr
  have hge := rank_one_pt_ge_neg_one hle
  have hR_nn : 0 ≤ (out v * R).trace.re := trace_mul_posSemidef_re_nonneg (out_psd v) hr.1
  have hY_nn : 0 ≤ (((1 : M (I × J)) + pt (out v)) * ptNegPart R hr).trace.re :=
    trace_mul_posSemidef_re_nonneg hge hY_psd
  have hXp_eq : pt (ptPosPart R hr) = R + pt (ptNegPart R hr) := by
    have h1 : ptPosPart R hr = pt R + ptNegPart R hr := by rw [← hsplit]; abel
    rw [h1]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [pt, partialTranspose]
  have htr : (out v * pt (ptPosPart R hr)).trace.re =
      (out v * R).trace.re + (pt (out v) * ptNegPart R hr).trace.re := by
    rw [hXp_eq, mul_add, trace_add, Complex.add_re]
    congr 1
    rw [← partialTranspose_trace_mul (out v) (pt (ptNegPart R hr))]
    unfold pt; rw [partialTranspose_involutive]
  rw [add_mul, one_mul, trace_add, Complex.add_re, hY_tr] at hY_nn
  linarith

/-- Sharp Antisymmetric GPB & Binegativity Theorem (all square dimensions `m ≥ 2`):
for `A_anti = 2 P_anti = pt(1 - |Ω⟩⟨Ω|)` (which satisfies `A_anti ≥ 0`, `pt(A_anti) ≤ 1`,
and `λ_min(pt A_anti) = -(m - 1)`), orthogonality `X_+ X_- = 0` sharpens the naive `(m - 1) N`
bound down to `(m - 2) N (1 + N) / (1 + 2 N) ≤ (m - 2) N`. -/
theorem gpb_antisym_sharp {m : ℕ} (hm : 2 ≤ m) {R : M (Fin m × Fin m)} (hr : state R) :
    let Ω : Fin m × Fin m → ℂ := fun p => if p.1 = p.2 then 1 else 0
    let A_anti : M (Fin m × Fin m) := pt ((1 : M (Fin m × Fin m)) - out Ω)
    A_anti.PosSemidef ∧ ((1 : M (Fin m × Fin m)) - pt A_anti).PosSemidef ∧
    -(A_anti * pt (ptPosPart R hr)).trace.re ≤
      ((m : ℝ) - 2) * neg R * ((1 + neg R) / (1 + 2 * neg R)) ∧
    -(A_anti * pt (ptPosPart R hr)).trace.re ≤ ((m : ℝ) - 2) * neg R := by
  intro Ω A_anti
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hA_psd : A_anti.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨partialTranspose_isHermitian (Matrix.isHermitian_one.sub (out_psd Ω).isHermitian), fun x => ?_⟩
    have hpt : ∀ a b c d : Fin m,
        A_anti (a, b) (c, d) =
        (if a = c ∧ b = d then (1 : ℂ) else 0) - (if a = d ∧ c = b then 1 else 0) := by
      intro a b c d
      simp only [A_anti, pt, partialTranspose, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq,
        out, vecMulVec_apply, Pi.star_apply, Ω]
      by_cases h1 : a = d <;> by_cases h2 : c = b <;> simp [h1, h2, eq_comm]
    have heval : star x ⬝ᵥ A_anti *ᵥ x =
        (((1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m, Complex.normSq (x (a, b) - x (b, a)) : ℝ) : ℂ) := by
      have hsplit : star x ⬝ᵥ A_anti *ᵥ x =
          (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b)) -
          (∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (b, a)) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, hpt, sub_mul, Finset.sum_sub_distrib,
          mul_sub, Pi.star_apply]
        congr 1
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; congr 1
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]; · simp
            · intro d _ hd; simp [Ne.symm hd]
            · intro hb; exact absurd (Finset.mem_univ _) hb
          · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; congr 1
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]; · simp
            · intro d _ hd; simp [Ne.symm hd]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc]
          · intro hb; exact absurd (Finset.mem_univ _) hb
      rw [hsplit]
      have hsym1 : (∑ a : Fin m, ∑ b : Fin m, star (x (b, a)) * x (b, a)) =
          ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (a, b) := by rw [Finset.sum_comm]
      have hsym2 : (∑ a : Fin m, ∑ b : Fin m, star (x (b, a)) * x (a, b)) =
          ∑ a : Fin m, ∑ b : Fin m, star (x (a, b)) * x (b, a) := by rw [Finset.sum_comm]
      have hnorm : ∀ a b : Fin m,
          ((Complex.normSq (x (a, b) - x (b, a)) : ℝ) : ℂ) =
          star (x (a, b)) * x (a, b) + star (x (b, a)) * x (b, a) -
          star (x (a, b)) * x (b, a) - star (x (b, a)) * x (a, b) := by
        intro a b; rw [← Complex.mul_conj, map_sub]; simp only [Complex.star_def]; ring
      push_cast; simp_rw [hnorm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym1, hsym2]; ring
    rw [heval]
    exact ofReal_nonneg_c (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _))
  have hptA : pt A_anti = (1 : M (Fin m × Fin m)) - out Ω := by
    dsimp [A_anti, pt]; rw [partialTranspose_involutive]
  have h1_sub : ((1 : M (Fin m × Fin m)) - pt A_anti).PosSemidef := by
    rw [hptA, sub_sub_cancel]; exact out_psd Ω
  obtain ⟨_, _, hsplit, hY_tr, hXp_tr, hN_nn⟩ := ptParts_spec hr
  let hx := partialTranspose_isHermitian hr.1.isHermitian
  let e : Fin m × Fin m → (Fin m × Fin m → ℂ) := fun k p => (hx.eigenvectorUnitary : M (Fin m × Fin m)) p k
  let μ : Fin m × Fin m → ℝ := hx.eigenvalues
  have hU_r : (hx.eigenvectorUnitary : M (Fin m × Fin m)) * (hx.eigenvectorUnitary : M (Fin m × Fin m))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hx.eigenvectorUnitary.prop
  have hparseval : ∑ k : Fin m × Fin m, Complex.normSq (star (e k) ⬝ᵥ Ω) = (m : ℝ) := by
    let U : M (Fin m × Fin m) := hx.eigenvectorUnitary
    have h1 : (∑ k : Fin m × Fin m, ((Complex.normSq (star (e k) ⬝ᵥ Ω) : ℝ) : ℂ)) =
        star Ω ⬝ᵥ Ω := by
      have hterm (k : Fin m × Fin m) : ((Complex.normSq (star (e k) ⬝ᵥ Ω) : ℝ) : ℂ) =
          (Uᴴ *ᵥ Ω) k * star ((Uᴴ *ᵥ Ω) k) := by
        have hUe : (Uᴴ *ᵥ Ω) k = star (e k) ⬝ᵥ Ω := by
          simp [mulVec, dotProduct, Matrix.conjTranspose_apply, e, U]
        rw [hUe, Complex.star_def, Complex.mul_conj]
      simp_rw [hterm]
      have h2 : (∑ k : Fin m × Fin m, (Uᴴ *ᵥ Ω) k * star ((Uᴴ *ᵥ Ω) k)) =
          star Ω ⬝ᵥ (U * Uᴴ) *ᵥ Ω := by
        have h3 : star Ω ⬝ᵥ (U * Uᴴ) *ᵥ Ω = star (Uᴴ *ᵥ Ω) ⬝ᵥ (Uᴴ *ᵥ Ω) := by
          rw [← Matrix.mulVec_mulVec]
          let w0 : Fin m × Fin m → ℂ := Uᴴ *ᵥ Ω
          have hL : star Ω ⬝ᵥ U *ᵥ w0 = ∑ k, (∑ a, star (Ω a) * U a k) * w0 k := by
            simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro a _; ring
          change star Ω ⬝ᵥ U *ᵥ w0 = star w0 ⬝ᵥ w0
          rw [hL]; simp only [dotProduct, Pi.star_apply]
          apply Finset.sum_congr rfl; intro k _; congr 1
          simp only [w0, mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          apply Finset.sum_congr rfl; intro a _; ring
        rw [h3]; simp only [dotProduct, Pi.star_apply]; apply Finset.sum_congr rfl; intro k _; ring
      rw [h2, hU_r, one_mulVec]
    have hOm_norm : star Ω ⬝ᵥ Ω = ((m : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Ω, Fintype.sum_prod_type]
      have hrow (a : Fin m) : (∑ b : Fin m, star (if a = b then (1 : ℂ) else 0) * (if a = b then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single a]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      simp_rw [hrow]; simp
    have hre := congrArg Complex.re (h1.trans hOm_norm)
    simpa [Complex.re_sum] using hre
  let w : Fin m × Fin m → ℝ := fun k => Complex.normSq (star (e k) ⬝ᵥ Ω)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => Complex.normSq_nonneg _
  let q_p : ℝ := ∑ k : Fin m × Fin m, if 0 ≤ μ k then w k else 0
  let q_n : ℝ := ∑ k : Fin m × Fin m, if 0 ≤ μ k then 0 else w k
  have hq_sum : q_p + q_n = (m : ℝ) := by
    dsimp [q_p, q_n]; rw [← Finset.sum_add_distrib]
    have hpt : ∀ k, (if 0 ≤ μ k then w k else 0) + (if 0 ≤ μ k then 0 else w k) = w k := fun k => by
      split_ifs <;> ring
    simp_rw [hpt]; exact hparseval
  have htr_out (k : Fin m × Fin m) : (out Ω * out (e k)).trace.re = w k := by
    have h1 : (out Ω * out (e k)).trace = (star (e k) ⬝ᵥ Ω) * star (star (e k) ⬝ᵥ Ω) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, out, vecMulVec_apply,
        dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _; ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hXp_eval : (out Ω * ptPosPart R hr).trace.re = ∑ k : Fin m × Fin m, max (μ k) 0 * w k := by
    unfold ptPosPart
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hk : (out Ω * out (fun p => (hx.eigenvectorUnitary : M (Fin m × Fin m)) p k)).trace.re = w k := htr_out k
    rw [hk]
  have hY_eval : (out Ω * ptNegPart R hr).trace.re = ∑ k : Fin m × Fin m, max (-μ k) 0 * w k := by
    unfold ptNegPart
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hk : (out Ω * out (fun p => (hx.eigenvectorUnitary : M (Fin m × Fin m)) p k)).trace.re = w k := htr_out k
    rw [hk]
  have htr_e (k : Fin m × Fin m) : (out (e k)).trace.re = 1 := by
    have hUU : (hx.eigenvectorUnitary : M (Fin m × Fin m))ᴴ * (hx.eigenvectorUnitary : M (Fin m × Fin m)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hx.eigenvectorUnitary.prop
    have h1 : (out (e k)).trace = ((hx.eigenvectorUnitary : M (Fin m × Fin m))ᴴ * (hx.eigenvectorUnitary : M (Fin m × Fin m))) k k := by
      simp [out, Matrix.trace, vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, e, mul_comm]
    rw [h1, hUU, Matrix.one_apply_eq, Complex.one_re]
  have hsum_pos : ∑ k : Fin m × Fin m, max (μ k) 0 = 1 + neg R := by
    rw [← hXp_tr]; unfold ptPosPart; rw [trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hk : (out (fun p => (hx.eigenvectorUnitary : M (Fin m × Fin m)) p k)).trace.re = 1 := htr_e k
    rw [hk, mul_one]
  have hsum_neg : ∑ k : Fin m × Fin m, max (-μ k) 0 = neg R := by
    rw [← hY_tr]; unfold ptNegPart; rw [trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hk : (out (fun p => (hx.eigenvectorUnitary : M (Fin m × Fin m)) p k)).trace.re = 1 := htr_e k
    rw [hk, mul_one]
  have hle_Xp : (out Ω * ptPosPart R hr).trace.re ≤ (1 + neg R) * q_p := by
    rw [hXp_eval, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 0 ≤ μ k
    · simp only [hk, ite_true]
      have h1 : max (μ k) 0 ≤ 1 + neg R :=
        hsum_pos ▸ Finset.single_le_sum (fun j _ => le_max_right (μ j) 0) (Finset.mem_univ k)
      exact mul_le_mul_of_nonneg_right h1 (hw_nn k)
    · simp only [hk, ite_false, mul_zero]
      have h0 : max (μ k) 0 = 0 := max_eq_right (le_of_not_ge hk)
      rw [h0, zero_mul]
  have hle_Y : (out Ω * ptNegPart R hr).trace.re ≤ neg R * q_n := by
    rw [hY_eval, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 0 ≤ μ k
    · simp only [hk, ite_true, mul_zero]
      have h0 : max (-μ k) 0 = 0 := max_eq_right (by linarith)
      rw [h0, zero_mul]
    · simp only [hk, ite_false]
      have h1 : max (-μ k) 0 ≤ neg R :=
        hsum_neg ▸ Finset.single_le_sum (fun j _ => le_max_right (-μ j) 0) (Finset.mem_univ k)
      exact mul_le_mul_of_nonneg_right h1 (hw_nn k)
  have hR_bound : (out Ω * ptPosPart R hr).trace.re ≤ 1 + (out Ω * ptNegPart R hr).trace.re := by
    have hnn := trace_mul_posSemidef_re_nonneg hA_psd hr.1
    rw [← partialTranspose_trace_mul A_anti R] at hnn
    change 0 ≤ (pt A_anti * pt R).trace.re at hnn
    rw [hptA, sub_mul, one_mul, trace_sub, partialTranspose_trace, hr.2, Complex.sub_re,
      Complex.one_re, ← hsplit, mul_sub, trace_sub, Complex.sub_re] at hnn
    linarith
  have hlhs_eq : -(A_anti * pt (ptPosPart R hr)).trace.re =
      (out Ω * ptPosPart R hr).trace.re - (1 + neg R) := by
    rw [← partialTranspose_trace_mul A_anti (pt (ptPosPart R hr))]
    have hinv : pt (pt (ptPosPart R hr)) = ptPosPart R hr := partialTranspose_involutive _
    change -(pt A_anti * pt (pt (ptPosPart R hr))).trace.re = _
    rw [hinv, hptA, sub_mul, one_mul, trace_sub, Complex.sub_re, hXp_tr]; ring
  have hden : 0 < 1 + 2 * neg R := by linarith
  have hmain : -(A_anti * pt (ptPosPart R hr)).trace.re ≤
      ((m : ℝ) - 2) * neg R * ((1 + neg R) / (1 + 2 * neg R)) := by
    rw [hlhs_eq, mul_div_assoc', le_div_iff₀ hden]
    have hRb : (out Ω * ptPosPart R hr).trace.re ≤ 1 + neg R * q_n := by linarith
    have h1 := mul_le_mul_of_nonneg_left hle_Xp hN_nn
    have h2 := mul_le_mul_of_nonneg_left hRb (by linarith : (0 : ℝ) ≤ 1 + neg R)
    have hsum_q : neg R * ((1 + neg R) * q_p) + (1 + neg R) * (neg R * q_n) =
        neg R * (1 + neg R) * (m : ℝ) := by
      rw [← hq_sum]; ring
    linarith
  refine ⟨hA_psd, h1_sub, hmain, hmain.trans ?_⟩
  have hfrac : (1 + neg R) / (1 + 2 * neg R) ≤ 1 := by
    rw [div_le_one hden]; linarith
  have hfac_nn : 0 ≤ ((m : ℝ) - 2) * neg R := mul_nonneg (by linarith) hN_nn
  calc ((m : ℝ) - 2) * neg R * ((1 + neg R) / (1 + 2 * neg R))
      ≤ ((m : ℝ) - 2) * neg R * 1 := mul_le_mul_of_nonneg_left hfrac hfac_nn
    _ = ((m : ℝ) - 2) * neg R := mul_one _

/-- Exact Two-Vector Spectral GPB Reduction Theorem:
if every orthonormal pair `(u, v)` on `I × J` admits `θ ∈ [0, 1]` and `T ≥ 0` with
`pt (|v⟩⟨v| + θ |u⟩⟨u| + T) ≥ 0` and `Re Tr(T) ≤ B`, then every state `R` and every
`A ≥ 0` with `pt A ≤ 1` satisfy `-Re Tr(A * pt(X_+)) ≤ B * neg R`. -/
theorem gpb_two_vector_reduction {B : ℝ} (hB : 0 ≤ B)
    (h2vec : ∀ (u v : I × J → ℂ),
      star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 → star u ⬝ᵥ v = 0 →
      ∃ (θ : ℝ) (T : M (I × J)), 0 ≤ θ ∧ θ ≤ 1 ∧ T.PosSemidef ∧
        (pt (out v + θ • out u + T)).PosSemidef ∧ T.trace.re ≤ B)
    {R A : M (I × J)} (hr : state R) (hA : A.PosSemidef)
    (hApt : ((1 : M (I × J)) - pt A).PosSemidef) :
    -(A * pt (ptPosPart R hr)).trace.re ≤ B * neg R := by
  obtain ⟨hXp_psd, hY_psd, hsplit, hY_tr, hXp_tr, hN_nn⟩ := ptParts_spec hr
  by_cases hN0 : neg R = 0
  · have hY0 : ptNegPart R hr = 0 := by
      have ht : (ptNegPart R hr).trace = 0 :=
        Complex.ext (by rw [hY_tr, hN0]; rfl) (Complex.nonneg_iff.mp hY_psd.trace_nonneg).2.symm
      exact hY_psd.trace_eq_zero_iff.mp ht
    have hXp_eq : pt (ptPosPart R hr) = R := by
      have h1 : ptPosPart R hr = pt R := by rw [← hsplit, hY0, sub_zero]
      rw [h1]; exact partialTranspose_involutive R
    rw [hXp_eq, hN0, mul_zero]
    linarith [trace_mul_posSemidef_re_nonneg hA hr.1]
  have hN_pos : 0 < neg R := lt_of_le_of_ne hN_nn (Ne.symm hN0)
  let hx := partialTranspose_isHermitian hr.1.isHermitian
  obtain ⟨_, horth⟩ := hermitian_spectral_sum hx
  let e : I × J → (I × J → ℂ) := fun k p => (hx.eigenvectorUnitary : M (I × J)) p k
  let μ : I × J → ℝ := hx.eigenvalues
  let K : M (I × J) := (1 : M (I × J)) - pt A
  have htr_e (k : I × J) : (out (e k)).trace.re = 1 := by
    have h1 : (out (e k)).trace = star (e k) ⬝ᵥ e k := by
      simp [out, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
    have hu := horth k k; simp only [ite_true] at hu
    rw [h1, hu, Complex.one_re]
  have hsum_pos : ∑ k : I × J, max (μ k) 0 = 1 + neg R := by
    rw [← hXp_tr]; unfold ptPosPart; rw [trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hk : (out (fun p => (hx.eigenvectorUnitary : M (I × J)) p k)).trace.re = 1 := htr_e k
    rw [hk, mul_one]
  have hsum_neg : ∑ k : I × J, max (-μ k) 0 = neg R := by
    rw [← hY_tr]; unfold ptNegPart; rw [trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hk : (out (fun p => (hx.eigenvectorUnitary : M (I × J)) p k)).trace.re = 1 := htr_e k
    rw [hk, mul_one]
  let Spos : Finset (I × J) := Finset.univ.filter fun k => 0 < μ k
  let Sneg : Finset (I × J) := Finset.univ.filter fun k => μ k < 0
  have hSpos_ne : Spos.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ k : I × J, max (μ k) 0 = 0 := Finset.sum_eq_zero fun k _ => by
      have hk : ¬ (0 < μ k) := fun hk => by
        have : k ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [h] at this; exact Finset.notMem_empty k this
      exact max_eq_right (le_of_not_gt hk)
    linarith
  have hSneg_ne : Sneg.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ k : I × J, max (-μ k) 0 = 0 := Finset.sum_eq_zero fun k _ => by
      have hk : ¬ (μ k < 0) := fun hk => by
        have : k ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [h] at this; exact Finset.notMem_empty k this
      exact max_eq_right (by linarith)
    linarith
  let fK (k : I × J) : ℝ := (K * out (e k)).trace.re
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image Spos fK hSpos_ne
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := Finset.exists_max_image Sneg fK hSneg_ne
  have hk₀_pos : 0 < μ k₀ := (Finset.mem_filter.mp hk₀_mem).2
  have hl₀_neg : μ l₀ < 0 := (Finset.mem_filter.mp hl₀_mem).2
  have hne : k₀ ≠ l₀ := fun heq => by rw [heq] at hk₀_pos; linarith
  have hu_n : star (e k₀) ⬝ᵥ e k₀ = 1 := by
    have h := horth k₀ k₀; simp only [ite_true] at h; exact h
  have hv_n : star (e l₀) ⬝ᵥ e l₀ = 1 := by
    have h := horth l₀ l₀; simp only [ite_true] at h; exact h
  have huv : star (e k₀) ⬝ᵥ e l₀ = 0 := by
    have h := horth k₀ l₀; simp only [hne, ite_false] at h; exact h
  obtain ⟨θ, T, hθ0, hθ1, hT_psd, hT_pt, hT_tr⟩ := h2vec (e k₀) (e l₀) hu_n hv_n huv
  have hKXp : (K * ptPosPart R hr).trace.re ≤ (1 + neg R) * fK k₀ := by
    have h1 : (K * ptPosPart R hr).trace.re = ∑ k : I × J, max (μ k) 0 * fK k := by
      unfold ptPosPart; rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, ← hsum_pos, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 0 < μ k
    · exact mul_le_mul_of_nonneg_left (hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
        (le_max_right _ _)
    · have h0 : max (μ k) 0 = 0 := max_eq_right (le_of_not_gt hk)
      rw [h0, zero_mul, zero_mul]
  have hKY : (K * ptNegPart R hr).trace.re ≤ neg R * fK l₀ := by
    have h1 : (K * ptNegPart R hr).trace.re = ∑ k : I × J, max (-μ k) 0 * fK k := by
      unfold ptNegPart; rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, ← hsum_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : μ k < 0
    · exact mul_le_mul_of_nonneg_left (hl₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
        (le_max_right _ _)
    · have h0 : max (-μ k) 0 = 0 := max_eq_right (by linarith)
      rw [h0, zero_mul, zero_mul]
  have hR_bound : (K * ptPosPart R hr).trace.re ≤ 1 + (K * ptNegPart R hr).trace.re := by
    have hnn := trace_mul_posSemidef_re_nonneg hA hr.1
    rw [← partialTranspose_trace_mul A R] at hnn
    change 0 ≤ (pt A * pt R).trace.re at hnn
    have h1 : (K * pt R).trace.re = 1 - (pt A * pt R).trace.re := by
      dsimp [K]; rw [sub_mul, one_mul, trace_sub, partialTranspose_trace, hr.2, Complex.sub_re,
        Complex.one_re]
    have h2 : (K * pt R).trace.re = (K * ptPosPart R hr).trace.re - (K * ptNegPart R hr).trace.re := by
      rw [← hsplit, mul_sub, trace_sub, Complex.sub_re]
    linarith
  have hpair : (fK l₀ - 1) + θ * (fK k₀ - 1) ≤ B := by
    have hnn := trace_mul_posSemidef_re_nonneg hA hT_pt
    rw [← partialTranspose_trace_mul A (pt (out (e l₀) + θ • out (e k₀) + T))] at hnn
    have hinv : pt (pt (out (e l₀) + θ • out (e k₀) + T)) = out (e l₀) + θ • out (e k₀) + T :=
      partialTranspose_involutive _
    change 0 ≤ (pt A * pt (pt (out (e l₀) + θ • out (e k₀) + T))).trace.re at hnn
    rw [hinv, mul_add, mul_add, Matrix.mul_smul, trace_add, trace_add, trace_smul,
      Complex.add_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hnn
    have hKT : (pt A * T).trace.re ≤ T.trace.re := by
      have h0 := trace_mul_posSemidef_re_nonneg hApt hT_psd
      rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at h0; linarith
    have hfK_eq (k : I × J) : fK k - 1 = -(pt A * out (e k)).trace.re := by
      dsimp [fK, K]; rw [sub_mul, one_mul, trace_sub, Complex.sub_re, htr_e k]; ring
    rw [hfK_eq l₀, hfK_eq k₀]; linarith
  have hlhs_eq : -(A * pt (ptPosPart R hr)).trace.re = (K * ptPosPart R hr).trace.re - (1 + neg R) := by
    rw [← partialTranspose_trace_mul A (pt (ptPosPart R hr))]
    have hinv : pt (pt (ptPosPart R hr)) = ptPosPart R hr := partialTranspose_involutive _
    change -(pt A * pt (pt (ptPosPart R hr))).trace.re = _
    rw [hinv]; dsimp [K]; rw [sub_mul, one_mul, trace_sub, Complex.sub_re, hXp_tr]; ring
  rw [hlhs_eq]
  have hRb : (K * ptPosPart R hr).trace.re ≤ 1 + neg R * fK l₀ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hRb (by linarith : (0 : ℝ) ≤ 1 + neg R)
  have h2 := mul_le_mul_of_nonneg_left hKXp (mul_nonneg hθ0 hN_nn)
  have hden_pos : 0 < 1 + (1 + θ) * neg R := by nlinarith
  have hcomb : (1 + (1 + θ) * neg R) * ((K * ptPosPart R hr).trace.re - (1 + neg R)) ≤
      neg R * (1 + neg R) * ((fK l₀ - 1) + θ * (fK k₀ - 1)) := by
    nlinarith
  have hstep2 : neg R * (1 + neg R) * ((fK l₀ - 1) + θ * (fK k₀ - 1)) ≤
      neg R * (1 + neg R) * B :=
    mul_le_mul_of_nonneg_left hpair (mul_nonneg hN_nn (by linarith))
  have hstep3 : neg R * (1 + neg R) * B ≤ (1 + (1 + θ) * neg R) * (B * neg R) := by
    have : 0 ≤ θ * neg R * (B * neg R) := mul_nonneg (mul_nonneg hθ0 hN_nn) (mul_nonneg hB hN_nn)
    nlinarith
  nlinarith

/-- Closed convex repair cone for GPB duality: `E_C = {pt P - S | P ≥ 0, S ≥ 0, Re Tr S ≤ C}`. -/
def gpbRepairSet (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : ℝ) : Set ((I × J) → (I × J) → ℂ) :=
  {X | ∃ S P : M (I × J), S.PosSemidef ∧ P.PosSemidef ∧ S.trace.re ≤ C ∧
    (pt P - S : M (I × J)) = Matrix.of X}

lemma gpbRepairSet_convex (C : ℝ) : Convex ℝ (gpbRepairSet I J C) := by
  rintro M₁ ⟨S₁, P₁, hS₁, hP₁, hc₁, hEq₁⟩ M₂ ⟨S₂, P₂, hS₂, hP₂, hc₂, hEq₂⟩ a b ha hb hab
  refine ⟨a • S₁ + b • S₂, a • P₁ + b • P₂,
    (hS₁.smul ha).add (hS₂.smul hb), (hP₁.smul ha).add (hP₂.smul hb), ?_, ?_⟩
  · rw [trace_add, trace_smul, trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im]
    have h1 := mul_le_mul_of_nonneg_left hc₁ ha
    have h2 := mul_le_mul_of_nonneg_left hc₂ hb
    have hC_eq : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
    linarith
  · ext i j
    have h1 := congrFun (congrFun hEq₁ i) j
    have h2 := congrFun (congrFun hEq₂ i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, pt, partialTranspose,
      Complex.real_smul, Matrix.of_apply, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
    rw [← h1, ← h2]; ring

lemma psd_le_trace_one {S : M ι} (hS : S.PosSemidef) {C : ℝ} (hC : S.trace.re ≤ C) :
    (C • (1 : M ι) - S).PosSemidef := by
  have hS0 : 0 ≤ S.trace.re := (Complex.nonneg_iff.mp hS.trace_nonneg).1
  by_cases htr0 : S.trace.re = 0
  · have hS_zero : S = 0 := by
      have ht : S.trace = 0 := Complex.ext htr0 (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm
      exact hS.trace_eq_zero_iff.mp ht
    rw [hS_zero, sub_zero]; exact Matrix.PosSemidef.one.smul (by linarith)
  · have hpos : 0 < S.trace.re := lt_of_le_of_ne hS0 (Ne.symm htr0)
    let P := (S.trace.re)⁻¹ • S
    have hP_psd : P.PosSemidef := hS.smul (inv_nonneg.mpr hpos.le)
    have hP_tr : P.trace = 1 := by
      have htr : S.trace = (S.trace.re : ℂ) :=
        Complex.ext rfl (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm
      rw [show P = (S.trace.re)⁻¹ • S from rfl, trace_smul, htr, Complex.real_smul,
        ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    have hle1 : ((1 : M ι) - P).PosSemidef := psd_le_one_of_trace_one hP_psd hP_tr
    have heq : C • (1 : M ι) - S = (C - S.trace.re) • (1 : M ι) + S.trace.re • ((1 : M ι) - P) := by
      have hSP : S.trace.re • P = S := smul_inv_smul₀ hpos.ne' S
      rw [smul_sub, sub_smul, hSP]; abel
    rw [heq]
    exact (Matrix.PosSemidef.one.smul (by linarith)).add (hle1.smul hpos.le)

lemma gpbRepairSet_isClosed {C : ℝ} (hC : 0 ≤ C) : IsClosed (gpbRepairSet I J C) := by
  let Kt : Set ((I × J) → (I × J) → ℂ) :=
    {S | Matrix.PosSemidef (Matrix.of S) ∧ (Matrix.of S).trace.re ≤ C}
  have hKt_closed : IsClosed Kt := by
    have h1 : IsClosed {S : (I × J) → (I × J) → ℂ | Matrix.PosSemidef (Matrix.of S)} :=
      posSemidef_isClosed
    have h2 : IsClosed {S : (I × J) → (I × J) → ℂ | (Matrix.of S).trace.re ≤ C} := by
      have hcont : Continuous (fun S : (I × J) → (I × J) → ℂ => (Matrix.of S).trace.re) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
        fun_prop
      exact isClosed_le hcont continuous_const
    exact h1.inter h2
  have hKt_compact : IsCompact Kt := by
    let B : Set ((I × J) → (I × J) → ℂ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) C
    have hB : IsCompact B :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 C
    refine hB.of_isClosed_subset hKt_closed ?_
    rintro S ⟨hS, htr⟩ i _ j _
    simpa [Metric.mem_closedBall, dist_zero_right] using
      posSemidef_entry_norm_le hC hS (psd_le_trace_one hS htr) i j
  have hpt_cont : Continuous (fun M : (I × J) → (I × J) → ℂ =>
      (fun (i j : I × J) => M (i.1, j.2) (j.1, i.2))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply (j.1, i.2)).comp (continuous_apply (i.1, j.2))
  have hPtPSD_closed : IsClosed {X : (I × J) → (I × J) → ℂ |
      Matrix.PosSemidef (pt (Matrix.of X))} :=
    posSemidef_isClosed.preimage hpt_cont
  refine IsSeqClosed.isClosed fun Mseq M hmem hlim => ?_
  choose Sseq Pseq hS hP htr hEq using hmem
  let SseqF : ℕ → (I × J) → (I × J) → ℂ := fun n i j => Sseq n i j
  obtain ⟨S, ⟨hS_psd, hS_tr⟩, φ, hφ_mono, hS_lim⟩ :=
    hKt_compact.tendsto_subseq (x := SseqF) (fun n => ⟨hS n, htr n⟩)
  have hM_sub : Filter.Tendsto (Mseq ∘ φ) Filter.atTop (nhds M) :=
    hlim.comp hφ_mono.tendsto_atTop
  have hsum_lim : Filter.Tendsto (fun n => Mseq (φ n) + SseqF (φ n))
      Filter.atTop (nhds (M + S)) := hM_sub.add hS_lim
  have hsum_mem : ∀ n, Matrix.PosSemidef (pt (Matrix.of (Mseq (φ n) + SseqF (φ n)))) := by
    intro n
    have h1 : Matrix.of (Mseq (φ n) + SseqF (φ n)) = pt (Pseq (φ n)) := by
      ext i j
      have he := congrFun (congrFun (hEq (φ n)) i) j
      simp only [Matrix.of_apply, Pi.add_apply, Matrix.sub_apply, SseqF] at he ⊢
      rw [← he]; ring
    rw [h1]; unfold pt; rw [partialTranspose_involutive]; exact hP (φ n)
  have hP_lim : Matrix.PosSemidef (pt (Matrix.of (M + S))) :=
    hPtPSD_closed.mem_of_tendsto hsum_lim (Filter.Eventually.of_forall hsum_mem)
  refine ⟨Matrix.of S, pt (Matrix.of (M + S)), hS_psd, hP_lim, hS_tr, ?_⟩
  ext i j
  have hinv : pt (pt (Matrix.of (M + S))) = Matrix.of (M + S) := partialTranspose_involutive _
  rw [hinv]; simp [Matrix.of_apply]

/-- GPB-to-`opt` Duality Theorem:
if every `A ≥ 0` with `pt A ≤ 1` satisfies `-Re Tr(A * pt(X_+)) ≤ B * neg R` (`0 ≤ B`),
then `opt R ≤ (1 + B) * neg R` (and strictly `<` when `0 < neg R` and `0 < B`). -/
theorem opt_le_of_gpb_bound {R : M (I × J)} (hr : state R) {B : ℝ} (hB : 0 ≤ B)
    (hgpb : ∀ A : M (I × J), A.PosSemidef → ((1 : M (I × J)) - pt A).PosSemidef →
      -(A * pt (ptPosPart R hr)).trace.re ≤ B * neg R) :
    opt R ≤ (1 + B) * neg R ∧ (0 < neg R → 0 < B → opt R < (1 + B) * neg R) := by
  obtain ⟨hXp_psd, hY_psd, hsplit, hY_tr, hXp_tr, hN_nn⟩ := ptParts_spec hr
  let C : ℝ := B * neg R
  have hC_nn : 0 ≤ C := mul_nonneg hB hN_nn
  have hmem : (ptPosPart R hr : (I × J) → (I × J) → ℂ) ∈ gpbRepairSet I J C := by
    by_contra hnot
    obtain ⟨f, u, hfu, huX⟩ :=
      geometric_hahn_banach_closed_point (gpbRepairSet_convex C) (gpbRepairSet_isClosed hC_nn) hnot
    let Emat (i j : I × J) (c : ℂ) : (I × J) → (I × J) → ℂ :=
      fun r s => if r = i ∧ s = j then c else 0
    let W : M (I × J) := Matrix.of fun j i => ⟨f (Emat i j 1), -f (Emat i j Complex.I)⟩
    have hf_eq (M : M (I × J)) : f M = (W * M).trace.re := by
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
      apply Finset.sum_congr rfl; intro j _; ring
    let X₀ : M (I × J) := (1 / 2 : ℝ) • (W + Wᴴ)
    have hX₀_herm : X₀.IsHermitian := by
      unfold X₀
      rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
        add_comm]
      simp
    have hf_herm {M : M (I × J)} (hM : M.IsHermitian) : f M = (X₀ * M).trace.re := by
      have h1 : (Wᴴ * M).trace.re = (W * M).trace.re := by
        have hc : (Wᴴ * M).trace = star (W * M).trace := by
          rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hM.eq, trace_mul_comm]
        rw [hc, Complex.star_def, Complex.conj_re]
      rw [hf_eq]; unfold X₀
      rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, h1]
      ring
    have h0_mem : (0 : (I × J) → (I × J) → ℂ) ∈ gpbRepairSet I J C := by
      refine ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simpa using hC_nn, ?_⟩
      ext i j; simp [pt, partialTranspose]
    have hu_pos : 0 < u := by
      have h := hfu _ h0_mem; rw [map_zero] at h; exact h
    let A₀ : M (I × J) := -pt X₀
    have hA₀_herm : A₀.IsHermitian := (partialTranspose_isHermitian hX₀_herm).neg
    have hA₀_psd : A₀.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hA₀_herm, fun v => ?_⟩
      have hreal : (star v ⬝ᵥ A₀ *ᵥ v).im = 0 := by
        have hc : star (star v ⬝ᵥ A₀ *ᵥ v) = star v ⬝ᵥ A₀ *ᵥ v := by
          simp only [dotProduct, mulVec, star_sum, star_mul, Pi.star_apply, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hA₀_herm.apply i j]; ring
        exact Complex.conj_eq_iff_im.mp hc
      rw [Complex.nonneg_iff]
      refine ⟨?_, hreal.symm⟩
      by_contra hneg; push Not at hneg
      let val : ℝ := -(star v ⬝ᵥ A₀ *ᵥ v).re
      have hval_pos : 0 < val := by linarith
      let r : ℝ := (u + 1) / val
      have hr_nn : 0 ≤ r := div_nonneg (by linarith) hval_pos.le
      let P₀ : M (I × J) := r • out v
      have hP₀_psd : P₀.PosSemidef := (out_psd v).smul hr_nn
      have hmemP : (pt P₀ : (I × J) → (I × J) → ℂ) ∈ gpbRepairSet I J C := by
        refine ⟨0, P₀, Matrix.PosSemidef.zero, hP₀_psd, by simpa using hC_nn, ?_⟩
        ext i j; simp; rfl
      have hlt := hfu _ hmemP
      rw [hf_herm (partialTranspose_isHermitian hP₀_psd.isHermitian)] at hlt
      have heval : (X₀ * pt P₀).trace.re = r * val := by
        have h1 : (X₀ * pt P₀).trace = -(A₀ * P₀).trace := by
          rw [← partialTranspose_trace_mul X₀ (pt P₀)]
          have hinv : pt (pt P₀) = P₀ := partialTranspose_involutive _
          change (pt X₀ * pt (pt P₀)).trace = -((-pt X₀) * P₀).trace
          rw [hinv]; simp [Matrix.trace_neg]
        have h2 : (A₀ * out v).trace = star v ⬝ᵥ A₀ *ᵥ v := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, out, vecMulVec_apply,
            dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        rw [h1, Complex.neg_re]; dsimp [P₀]
        rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h2]
        dsimp [val]; ring
      rw [heval] at hlt
      have hrval : r * val = u + 1 := div_mul_cancel₀ _ hval_pos.ne'
      linarith
    have hX₀_eq : X₀ = -pt A₀ := by
      dsimp [A₀]
      have hneg : pt (-pt X₀) = -pt (pt X₀) := by ext i j; simp [pt, partialTranspose]
      rw [hneg, show pt (pt X₀) = X₀ from partialTranspose_involutive X₀, neg_neg]
    have hptA₀_smul_herm : ∀ t : ℝ, (t • pt A₀).IsHermitian := fun t => by
      rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, (partialTranspose_isHermitian hA₀_herm).eq]
    by_cases hC0 : C = 0
    · -- Scale `A₀` down so `pt A ≤ 1`
      let M_n : ℝ := ∑ i : I × J, ∑ j : I × J, ‖pt A₀ i j‖ + 1
      have hMn_pos : 0 < M_n := by
        have : 0 ≤ ∑ i : I × J, ∑ j : I × J, ‖pt A₀ i j‖ :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
        linarith
      let A : M (I × J) := M_n⁻¹ • A₀
      have hA_psd : A.PosSemidef := hA₀_psd.smul (inv_nonneg.mpr hMn_pos.le)
      have hApt_le1 : ((1 : M (I × J)) - pt A).PosSemidef := by
        have hptA : pt A = M_n⁻¹ • pt A₀ := by ext i j; rfl
        rw [hptA, Matrix.posSemidef_iff_dotProduct_mulVec]
        have hherm : ((1 : M (I × J)) - M_n⁻¹ • pt A₀).IsHermitian :=
          Matrix.isHermitian_one.sub (hptA₀_smul_herm _)
        refine ⟨hherm, fun v => ?_⟩
        have him : (star v ⬝ᵥ ((1 : M (I × J)) - M_n⁻¹ • pt A₀) *ᵥ v).im = 0 := by
          have hc : star (star v ⬝ᵥ ((1 : M (I × J)) - M_n⁻¹ • pt A₀) *ᵥ v) =
              star v ⬝ᵥ ((1 : M (I × J)) - M_n⁻¹ • pt A₀) *ᵥ v := by
            simp only [dotProduct, mulVec, star_sum, star_mul, Pi.star_apply, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [hherm.apply i j]; ring
          exact Complex.conj_eq_iff_im.mp hc
        rw [Complex.nonneg_iff]; refine ⟨?_, him.symm⟩
        rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hv_norm : (star v ⬝ᵥ v).re = ∑ i : I × J, ‖v i‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hbd : (star v ⬝ᵥ pt A₀ *ᵥ v).re ≤ M_n * ∑ i : I × J, ‖v i‖ ^ 2 := by
          have h1 : (star v ⬝ᵥ pt A₀ *ᵥ v).re ≤ ‖star v ⬝ᵥ pt A₀ *ᵥ v‖ := Complex.re_le_norm _
          have h2 : ‖star v ⬝ᵥ pt A₀ *ᵥ v‖ ≤ ∑ i : I × J, ∑ j : I × J, ‖pt A₀ i j‖ * (‖v i‖ * ‖v j‖) := by
            simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, norm_star]; linarith
          have h3 : ∑ i : I × J, ∑ j : I × J, ‖pt A₀ i j‖ * (‖v i‖ * ‖v j‖) ≤
              (∑ i : I × J, ∑ j : I × J, ‖pt A₀ i j‖) * ∑ k : I × J, ‖v k‖ ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ => ?_
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            have hi : ‖v i‖ ^ 2 ≤ ∑ k : I × J, ‖v k‖ ^ 2 :=
              Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
            have hj : ‖v j‖ ^ 2 ≤ ∑ k : I × J, ‖v k‖ ^ 2 :=
              Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
            nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
          have hsn : 0 ≤ ∑ k : I × J, ‖v k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
          have : ∑ i : I × J, ∑ j : I × J, ‖pt A₀ i j‖ ≤ M_n := by dsimp [M_n]; linarith
          nlinarith
        rw [hv_norm]
        have := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hMn_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hMn_pos.ne', one_mul] at this
        linarith
      have hbad := hgpb A hA_psd hApt_le1
      rw [hf_herm hXp_psd.isHermitian, hX₀_eq] at huX
      have hev : -(A * pt (ptPosPart R hr)).trace.re = M_n⁻¹ * ((-pt A₀) * ptPosPart R hr).trace.re := by
        rw [← partialTranspose_trace_mul A (pt (ptPosPart R hr))]
        have hinv : pt (pt (ptPosPart R hr)) = ptPosPart R hr := partialTranspose_involutive _
        change -(pt A * pt (pt (ptPosPart R hr))).trace.re = _
        rw [hinv, show pt A = M_n⁻¹ • pt A₀ by ext i j; rfl, Matrix.smul_mul, trace_smul,
          Matrix.neg_mul, trace_neg, Complex.neg_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hev] at hbad
      have hpos : 0 < M_n⁻¹ * ((-pt A₀) * ptPosPart R hr).trace.re :=
        mul_pos (inv_pos.mpr hMn_pos) (lt_trans hu_pos huX)
      change _ ≤ C at hbad; rw [hC0] at hbad; linarith
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      let A : M (I × J) := (C / u) • A₀
      have hA_psd : A.PosSemidef := hA₀_psd.smul (div_nonneg hC_pos.le hu_pos.le)
      have hApt_le1 : ((1 : M (I × J)) - pt A).PosSemidef := by
        have hptA : pt A = (C / u) • pt A₀ := by ext i j; rfl
        rw [hptA, Matrix.posSemidef_iff_dotProduct_mulVec]
        have hherm : ((1 : M (I × J)) - (C / u) • pt A₀).IsHermitian :=
          Matrix.isHermitian_one.sub (hptA₀_smul_herm _)
        refine ⟨hherm, fun v => ?_⟩
        have him : (star v ⬝ᵥ ((1 : M (I × J)) - (C / u) • pt A₀) *ᵥ v).im = 0 := by
          have hc : star (star v ⬝ᵥ ((1 : M (I × J)) - (C / u) • pt A₀) *ᵥ v) =
              star v ⬝ᵥ ((1 : M (I × J)) - (C / u) • pt A₀) *ᵥ v := by
            simp only [dotProduct, mulVec, star_sum, star_mul, Pi.star_apply, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [hherm.apply i j]; ring
          exact Complex.conj_eq_iff_im.mp hc
        rw [Complex.nonneg_iff]; refine ⟨?_, him.symm⟩
        by_cases hv0 : (star v ⬝ᵥ v).re = 0
        · have hv_zero : v = 0 := by
            funext i
            have hsum : ∑ k : I × J, Complex.normSq (v k) = 0 := by
              rw [← hv0]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
              apply Finset.sum_congr rfl; intro k _
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
            have hk : Complex.normSq (v i) = 0 := by
              have := Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (v k)) (Finset.mem_univ i)
              linarith [Complex.normSq_nonneg (v i)]
            exact Complex.normSq_eq_zero.mp hk
          rw [hv_zero]; simp
        · have hvn_nn : 0 ≤ (star v ⬝ᵥ v).re := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_nonneg fun k _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
            exact Complex.normSq_nonneg _
          have hvn_pos : 0 < (star v ⬝ᵥ v).re := lt_of_le_of_ne hvn_nn (Ne.symm hv0)
          let S₀ : M (I × J) := (C / (star v ⬝ᵥ v).re) • out v
          have hS₀_psd : S₀.PosSemidef := (out_psd v).smul (div_nonneg hC_pos.le hvn_pos.le)
          have hS₀_tr : S₀.trace.re = C := by
            have htrv : (out v).trace.re = (star v ⬝ᵥ v).re := by
              simp [out, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
            dsimp [S₀]
            rw [trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, htrv, div_mul_cancel₀ _ hvn_pos.ne']
          have hmemS : ((-S₀ : M (I × J)) : (I × J) → (I × J) → ℂ) ∈ gpbRepairSet I J C := by
            refine ⟨S₀, 0, hS₀_psd, Matrix.PosSemidef.zero, hS₀_tr.le, ?_⟩
            ext i j; simp [pt, partialTranspose]; rfl
          have hlt := hfu _ hmemS
          rw [hf_herm hS₀_psd.isHermitian.neg, hX₀_eq] at hlt
          have heval : ((-pt A₀) * (-S₀)).trace.re = (C / (star v ⬝ᵥ v).re) * (star v ⬝ᵥ pt A₀ *ᵥ v).re := by
            rw [neg_mul_neg]; dsimp [S₀]
            rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            congr 1
            have htr : (pt A₀ * out v).trace = star v ⬝ᵥ pt A₀ *ᵥ v := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, out, vecMulVec_apply,
                dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _; ring
            rw [htr]
          rw [heval] at hlt
          rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
            Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have h1 : C * (star v ⬝ᵥ pt A₀ *ᵥ v).re < u * (star v ⬝ᵥ v).re := by
            have hlt' : C * (star v ⬝ᵥ pt A₀ *ᵥ v).re / (star v ⬝ᵥ v).re < u := by
              simpa [div_mul_eq_mul_div] using hlt
            exact (div_lt_iff₀ hvn_pos).mp hlt'
          have h2 : (C / u) * (star v ⬝ᵥ pt A₀ *ᵥ v).re < (star v ⬝ᵥ v).re := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hu_pos]; linarith
          linarith
      have hbad := hgpb A hA_psd hApt_le1
      rw [hf_herm hXp_psd.isHermitian, hX₀_eq] at huX
      have hev : -(A * pt (ptPosPart R hr)).trace.re = (C / u) * ((-pt A₀) * ptPosPart R hr).trace.re := by
        rw [← partialTranspose_trace_mul A (pt (ptPosPart R hr))]
        have hinv : pt (pt (ptPosPart R hr)) = ptPosPart R hr := partialTranspose_involutive _
        change -(pt A * pt (pt (ptPosPart R hr))).trace.re = _
        rw [hinv, show pt A = (C / u) • pt A₀ by ext i j; rfl, Matrix.smul_mul, trace_smul,
          Matrix.neg_mul, trace_neg, Complex.neg_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hev] at hbad
      change _ ≤ C at hbad
      have hgt : C < (C / u) * ((-pt A₀) * ptPosPart R hr).trace.re := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hu_pos]; nlinarith
      linarith
  obtain ⟨S, P, hS_psd, hP_psd, hS_tr, hEq⟩ := hmem
  have hX_plus_S : ptPosPart R hr + S = pt P := by
    ext i j
    have h1 := congrFun (congrFun hEq i) j
    change pt P i j - S i j = ptPosPart R hr i j at h1
    simp only [Matrix.add_apply]; linear_combination h1.symm
  let Q : M (I × J) := ptNegPart R hr + S
  have hQ_psd : Q.PosSemidef := hY_psd.add hS_psd
  have hQ_tr : Q.trace.re ≤ (1 + B) * neg R := by
    dsimp [Q]; rw [trace_add, Complex.add_re, hY_tr]; linarith
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by dsimp [X]; rw [partialTranspose_trace]; exact hr.2
  let q : ℝ := Q.trace.re
  have hq0 : 0 ≤ q := (Complex.nonneg_iff.mp hQ_psd.trace_nonneg).1
  have hden : 0 < 1 + q := by positivity
  have qt : Q.trace = (q : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hQ_psd.trace_nonneg).2.symm
  have hXQ_eq : X + Q = ptPosPart R hr + S := by
    dsimp [X, Q]; rw [← hsplit]; abel
  let W : M (I × J) := (1 + q)⁻¹ • (X + Q)
  have hW_psd : W.PosSemidef := by
    rw [show W = (1 + q)⁻¹ • (ptPosPart R hr + S) by dsimp [W]; rw [hXQ_eq]]
    exact (hXp_psd.add hS_psd).smul (inv_nonneg.mpr hden.le)
  have hW_tr : W.trace = 1 := by
    rw [show W = (1 + q)⁻¹ • (X + Q) from rfl, trace_smul, trace_add, tx, qt, Complex.real_smul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hden.ne', Complex.ofReal_one]
  have hS_ppt : ppt (pt W) := by
    refine ⟨⟨?_, ?_⟩, by unfold pt; rw [partialTranspose_involutive]; exact hW_psd⟩
    · have heq : pt W = (1 + q)⁻¹ • P := by
        have h1 : pt (X + Q) = P := by
          rw [hXQ_eq, hX_plus_S]; exact partialTranspose_involutive P
        have h2 : pt W = (1 + q)⁻¹ • pt (X + Q) := by ext i j; rfl
        rw [h2, h1]
      rw [heq]; exact hP_psd.smul (inv_nonneg.mpr hden.le)
    · unfold pt; rw [partialTranspose_trace]; exact hW_tr
  let Z : M (I × J) := (1 + q)⁻¹ • (Q + q • ptNegPart R hr)
  have hZ_psd : Z.PosSemidef := (hQ_psd.add (hY_psd.smul hq0)).smul (inv_nonneg.mpr hden.le)
  have hpos : (X - W + Z).PosSemidef := by
    have heq : X - W + Z = (q / (1 + q)) • ptPosPart R hr := by
      have hW1 : (1 + q) • W = X + Q := smul_inv_smul₀ hden.ne' _
      have hZ1 : (1 + q) • Z = Q + q • ptNegPart R hr := smul_inv_smul₀ hden.ne' _
      have hXY : X + ptNegPart R hr = ptPosPart R hr := by dsimp [X]; rw [← hsplit]; abel
      apply smul_right_injective (M (I × J)) hden.ne'
      dsimp only
      rw [smul_add, smul_sub, hW1, hZ1, smul_smul, mul_div_cancel₀ _ hden.ne', ← hXY, add_smul,
        one_smul, smul_add]
      abel
    rw [heq]; exact hXp_psd.smul (div_nonneg hq0 hden.le)
  have hu := traceNorm_le_of_posSemidef_repair (hx.sub hW_psd.isHermitian) hZ_psd hpos
  rw [trace_sub, tx, hW_tr, sub_self, Complex.zero_re] at hu
  have hZ_tr : Z.trace.re = (q + q * neg R) / (1 + q) := by
    unfold Z
    rw [trace_smul, trace_add, trace_smul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, hY_tr]
    change (1 + q)⁻¹ * (q + q * neg R) = (q + q * neg R) / (1 + q)
    ring
  have hdist : dist R (pt W) ≤ (q + q * neg R) / (1 + q) := by
    unfold dist pt; rw [partialTranspose_involutive]
    change tn (X - W) / 2 ≤ _; unfold tn; rw [hZ_tr] at hu; linarith
  have hbdd : BddBelow {d | ∃ S, ppt S ∧ d = dist R S} :=
    ⟨0, by rintro _ ⟨S, _, rfl⟩; exact div_nonneg (traceNorm_nonneg _) (by norm_num)⟩
  have hopt_le : opt R ≤ (q + q * neg R) / (1 + q) :=
    le_trans (csInf_le hbdd ⟨pt W, hS_ppt, rfl⟩) hdist
  change q ≤ (1 + B) * neg R at hQ_tr
  constructor
  · refine hopt_le.trans ?_
    rw [div_le_iff₀ hden]
    have hqN : q * neg R ≤ (1 + B) * neg R * q := by
      have h1 : 0 ≤ q * neg R := mul_nonneg hq0 hN_nn
      calc q * neg R = 1 * (q * neg R) := (one_mul _).symm
        _ ≤ (1 + B) * (q * neg R) := mul_le_mul_of_nonneg_right (by linarith) h1
        _ = (1 + B) * neg R * q := by ring
    linarith
  · intro hN_pos hB_pos
    have hq_ge_N : neg R ≤ q := by
      have hS0 : 0 ≤ S.trace.re := (Complex.nonneg_iff.mp hS_psd.trace_nonneg).1
      dsimp [q, Q]; rw [trace_add, Complex.add_re, hY_tr]; linarith
    have hq_pos : 0 < q := lt_of_lt_of_le hN_pos hq_ge_N
    refine lt_of_le_of_lt hopt_le ?_
    rw [div_lt_iff₀ hden]
    have hqN : q * neg R < (1 + B) * neg R * q := by
      have h1 : 0 < q * neg R := mul_pos hq_pos hN_pos
      calc q * neg R = 1 * (q * neg R) := (one_mul _).symm
        _ < (1 + B) * (q * neg R) := mul_lt_mul_of_pos_right (by linarith) h1
        _ = (1 + B) * neg R * q := by ring
    linarith

/-- End-to-End Two-Vector Repair Bound on `sharpConstant m n`:
any uniform two-vector repair cost `B ≥ 0` on `Fin m × Fin n` immediately yields
`sharpConstant m n ≤ 1 + B`. -/
theorem sharpConstant_le_of_two_vector_repair {m n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h2vec : ∀ (u v : Fin m × Fin n → ℂ),
      star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 → star u ⬝ᵥ v = 0 →
      ∃ (θ : ℝ) (T : M (Fin m × Fin n)), 0 ≤ θ ∧ θ ≤ 1 ∧ T.PosSemidef ∧
        (pt (out v + θ • out u + T)).PosSemidef ∧ T.trace.re ≤ B) :
    sharpConstant m n ≤ 1 + B := by
  unfold sharpConstant
  let S : Set ℝ := {r : ℝ | ∃ R : M (Fin m × Fin n), state R ∧ 0 < neg R ∧ r = opt R / neg R}
  change sSup S ≤ 1 + B
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨R, hR, hpos, rfl⟩
    refine (div_le_iff₀ hpos).mpr ?_
    exact (opt_le_of_gpb_bound hR hB (fun A hA hApt => gpb_two_vector_reduction hB h2vec hR hA hApt)).1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    linarith

end GanardiSquare
