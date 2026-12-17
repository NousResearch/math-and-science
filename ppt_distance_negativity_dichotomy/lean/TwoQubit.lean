import NousLib.BipartitePinchingRepair
/- Definitions and target convention adapted from FormalConjectures/OpenQuantumProblems/18.lean
   Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0 -/
open scoped Matrix ComplexOrder MatrixOrder
open Matrix
noncomputable section
namespace OpenQuantumProblem18
variable {n m : Type*}
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

theorem ptHerm {X : Matrix (n × m) (n × m) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => hX.apply (i.1, j.2) (j.1, i.2)

abbrev Sq (ι : Type) := Matrix ι ι ℂ
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem cfcCert [DecidableEq I] {X B : Sq I} (hx : X.IsHermitian) (hb : B.PosSemidef)
    (hs : B * B = X * X) : cfc (fun t : ℝ => |t|) X = B := by
  rw [show (fun t : ℝ => |t|) = (fun t : ℝ => ‖t‖) from funext fun t => (Real.norm_eq_abs t).symm,
      ← CFC.abs_eq_cfc_norm X hx.isSelfAdjoint]
  change CFC.sqrt (star X * X) = B
  rw [hx.isSelfAdjoint]
  exact CFC.sqrt_unique hs (Matrix.nonneg_iff_posSemidef.mpr hb)

structure Bad (A B : Sq (I × J)) : Prop where
  density : IsDensityMatrix A
  pos : B.PosSemidef
  square : B * B = partialTranspose A * partialTranspose A
  fails : ¬ (partialTranspose B).PosSemidef

theorem Bad.failure [DecidableEq I] [DecidableEq J] {A B : Sq (I × J)} (h : Bad A B) :
    ¬ (partialTranspose (cfc (fun t : ℝ => |t|) (partialTranspose A))).PosSemidef := by
  rw [cfcCert (ptHerm h.density.1.isHermitian) h.pos h.square]
  exact h.fails

abbrev D := Fin 2 × Fin 3
abbrev Grid := Matrix D D ℕ
def v (a b c d e f : ℕ) (i : D) : ℕ := ![![a,b,c], ![d,e,f]] i.1 i.2
def ray (x : D → ℕ) : Grid := vecMulVec x x
def R : Grid := (56:ℕ) • (ray (v 0 2 2 0 0 0) + ray (v 1 0 0 0 2 1))
def B : Grid := (56:ℕ) • ray (v 1 0 0 0 0 0) + (56:ℕ) • ray (v 0 0 0 0 2 1) +
    ray (v 0 16 13 4 0 0) + (14:ℕ) • ray (v 0 0 1 2 0 0) + (49:ℕ) • ray (v 0 0 1 0 0 0)
def T (A : Grid) : Grid := fun i j => A (i.1,j.2) (j.1,i.2)
def cx (A : Grid) : Sq D := A.map Nat.cast
def scaled (A : Grid) := (1/784 : ℂ) • cx A
def rho := scaled R
def root := scaled B

theorem rayPos (x : D → ℕ) : (cx (ray x)).PosSemidef := by
  have h : cx (ray x) = vecMulVec (fun i => (x i : ℂ)) (star (fun i => (x i : ℂ))) := by
    apply Matrix.ext
    intro i j
    simp [cx, ray, vecMulVec_apply]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

theorem addPos {X Y : Grid} (h : (cx X).PosSemidef) (k : (cx Y).PosSemidef) :
    (cx (X + Y)).PosSemidef := by
  unfold cx
  rw [Matrix.map_add _ (fun a b => Nat.cast_add a b)]
  exact h.add k

theorem mulPos (a : ℕ) {X : Grid} (h : (cx X).PosSemidef) : (cx (a • X)).PosSemidef := by
  have he : cx (a • X) = (a : ℂ) • cx X := by
    apply Matrix.ext
    intro i j
    change ((a • X i j : ℕ) : ℂ) = (a : ℂ) * (X i j : ℂ)
    rw [nsmul_eq_mul, Nat.cast_id, Nat.cast_mul]
  rw [he]
  exact h.smul (Nat.cast_nonneg a)

theorem state : IsDensityMatrix rho := by
  constructor
  · exact (mulPos 56 (addPos (rayPos _) (rayPos _))).smul (by positivity : (0:ℂ) ≤ 1/784)
  · have ht : R.trace = 784 := by decide +kernel
    have ht' : (cx R).trace = (R.trace : ℂ) := by simp [cx, Matrix.trace]
    unfold rho scaled
    rw [Matrix.trace_smul, ht', ht]
    norm_num

theorem rootPos : root.PosSemidef := by
  have h : (cx B).PosSemidef := by
    unfold B
    exact addPos (addPos (addPos (addPos (mulPos 56 (rayPos _)) (mulPos 56 (rayPos _)))
      (rayPos _)) (mulPos 14 (rayPos _))) (mulPos 49 (rayPos _))
  exact h.smul (by positivity : (0:ℂ) ≤ 1/784)

theorem squares : root * root = partialTranspose rho * partialTranspose rho := by
  have hn : ∀ i j, (B * B) i j = (T R * T R) i j := by decide +kernel
  have he := congrArg cx (Matrix.ext hn)
  unfold cx at he
  rw [Matrix.map_mul_natCast, Matrix.map_mul_natCast] at he
  change scaled B * scaled B = scaled (T R) * scaled (T R)
  unfold scaled cx
  rw [Matrix.smul_mul, Matrix.mul_smul, he, Matrix.smul_mul, Matrix.mul_smul]

theorem negative : ¬ (partialTranspose root).PosSemidef := by
  intro h
  let w : Fin 2 → D := ![(0,0),(1,2)]
  have hc := (h.submatrix w).det_nonneg
  have e : (T B) (0,0) (0,0) = 56 ∧ (T B) (1,2) (1,2) = 56 ∧
      (T B) (0,0) (1,2) = 80 ∧ (T B) (1,2) (0,0) = 80 := by decide +kernel
  have he : ((partialTranspose root).submatrix w w).det = ((-(51/9604:ℝ)):ℂ) := by
    change ((scaled (T B)).submatrix w w).det = _
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      scaled, cx, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, e.1, e.2.1, e.2.2.1, e.2.2.2]
    norm_num
  rw [he, Complex.nonneg_iff] at hc
  norm_num at hc

theorem example23 : Bad rho root := ⟨state, rootPos, squares, negative⟩

section Padding
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def E (f : I ↪ J) : Matrix J I ℂ := of fun i j => if f j = i then 1 else 0
def pad (f : I ↪ J) (A : Sq I) : Sq J := E f * A * (E f)ᴴ

omit [Fintype I] in
theorem isom (f : I ↪ J) : (E f)ᴴ * E f = 1 := by
  ext i j
  rw [Matrix.one_apply]
  simp [E, Matrix.mul_apply, f.injective.eq_iff, eq_comm]

theorem padProd (f : I ↪ J) (A B : Sq I) : pad f A * pad f B = pad f (A * B) := by
  unfold pad
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E f)ᴴ (E f), isom, Matrix.one_mul]

set_option maxHeartbeats 1800000 in
omit [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] in
theorem padPT (f : I ↪ K) (g : J ↪ L) (A : Sq (I × J)) :
    partialTranspose (pad (f.prodMap g) A) = pad (f.prodMap g) (partialTranspose A) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  have ep (a : I) (b : J) : (f.prodMap g) (a,b) = (f a, g b) := rfl
  have form (X : Sq (I × J)) (r s : K × L) :
      pad (f.prodMap g) X r s = ∑ a : I × J, ∑ b : I × J,
        E (f.prodMap g) r b * X b a * star (E (f.prodMap g) s a) := by
    unfold pad
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  change pad (f.prodMap g) A (i,l) (k,j) = pad (f.prodMap g) (partialTranspose A) (i,j) (k,l)
  rw [form, form]
  have et (a : I) (b : J) (x : K) (y : L) : E (f.prodMap g) (x,y) (a,b) =
      (if f a = x ∧ g b = y then 1 else 0) := by simp [E, ep]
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
    by_cases hd : g d = j <;> simp [ha,hb,hc,hd]

theorem Bad.lift {A B : Sq (I × J)} (h : Bad A B) (f : I ↪ K) (g : J ↪ L) :
    Bad (pad (f.prodMap g) A) (pad (f.prodMap g) B) := by
  refine ⟨⟨h.density.1.mul_mul_conjTranspose_same _, ?_⟩, h.pos.mul_mul_conjTranspose_same _, ?_, ?_⟩
  · unfold pad
    rw [Matrix.trace_mul_cycle, isom, Matrix.one_mul, h.density.2]
  · rw [padPT, padProd, padProd, h.square]
  · rw [padPT]
    intro hp
    have hq := hp.conjTranspose_mul_mul_same (E (f.prodMap g))
    unfold pad at hq
    simp only [← Matrix.mul_assoc, isom, Matrix.one_mul] at hq
    rw [Matrix.mul_assoc, isom, Matrix.mul_one] at hq
    exact h.fails hq
end Padding

def flipM (A : Sq (I × J)) : Sq (J × I) := A.submatrix Prod.swap Prod.swap

theorem flipProd (A B : Sq (I × J)) : flipM A * flipM B = flipM (A * B) :=
  Matrix.submatrix_mul_equiv A B Prod.swap (Equiv.prodComm J I) Prod.swap

omit [Fintype I] [Fintype J] in
theorem flipPT (A : Sq (I × J)) : partialTranspose (flipM A) = flipM (partialTranspose A)ᵀ := rfl

theorem Bad.flip {A B : Sq (I × J)} (h : Bad A B) : Bad (flipM A) (flipM Bᵀ) := by
  refine ⟨⟨h.density.1.submatrix _, ?_⟩, h.pos.transpose.submatrix _, ?_, ?_⟩
  · change (∑ i : J × I, A i.swap i.swap) = 1
    exact ((Equiv.prodComm J I).sum_comp (fun j => A j j)).trans h.density.2
  · rw [flipPT, flipProd, flipProd, ← Matrix.transpose_mul, ← Matrix.transpose_mul, h.square]
  · intro hp
    exact h.fails (hp.submatrix (@Prod.swap I J))

theorem boundary (m n : ℕ) (h : 2 ≤ m ∧ 3 ≤ n ∨ 3 ≤ m ∧ 2 ≤ n) :
    ∃ σ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, IsDensityMatrix σ ∧
      ¬ (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  rcases h with h | h
  · have p := example23.lift (Fin.castLEEmb h.1) (Fin.castLEEmb h.2)
    exact ⟨_, p.density, p.failure⟩
  · have p := example23.flip.lift (Fin.castLEEmb h.1) (Fin.castLEEmb h.2)
    exact ⟨_, p.density, p.failure⟩
end OpenQuantumProblem18

namespace OpenQuantumProblem18
open scoped Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ket (x : I × J → ℂ) : Matrix I J ℂ := of fun i j => x (i,j)

omit [DecidableEq I] [DecidableEq J] in
theorem pureSquare (x : I × J → ℂ) :
    partialTranspose (vecMulVec x (star x)) * partialTranspose (vecMulVec x (star x)) =
    (ket x * (ket x)ᴴ) ⊗ₖ ((ket x)ᴴ * ket x) := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [partialTranspose, vecMulVec_apply, Pi.star_apply, ket, Matrix.conjTranspose_apply, Matrix.of_apply]
  ring

set_option maxHeartbeats 1800000 in
theorem purePositive (x : I × J → ℂ) :
    (partialTranspose (cfc (fun t : ℝ => |t|) (partialTranspose (vecMulVec x (star x))))).PosSemidef := by
  let U := ket x * (ket x)ᴴ
  let V := (ket x)ᴴ * ket x
  have hu : 0 ≤ U := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose _)
  have hv : 0 ≤ V := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have pu := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg U)
  have pv := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
  have he : (CFC.sqrt U ⊗ₖ CFC.sqrt V) * (CFC.sqrt U ⊗ₖ CFC.sqrt V) =
      partialTranspose (vecMulVec x (star x)) * partialTranspose (vecMulVec x (star x)) := by
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self U hu,
      CFC.sqrt_mul_sqrt_self V hv, pureSquare]
  rw [cfcCert (ptHerm (posSemidef_vecMulVec_self_star x).isHermitian) (pu.kronecker pv) he]
  exact pu.kronecker pv.transpose

omit [DecidableEq I] in
theorem rankMinor (A : Sq I) (r c : Fin 2 → I) (h : (A.submatrix r c).det ≠ 0) : 2 ≤ A.rank := by
  have hp := Matrix.rank_mul_le_left (A.submatrix r c) (A.submatrix r c)⁻¹
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.rank_one, Fintype.card_fin] at hp
  exact hp.trans (Matrix.rank_submatrix_le _ _ _)

omit [DecidableEq I] in
theorem oneRay (A : Sq I) (h : IsDensityMatrix A) (hr : A.rank ≤ 1) :
    ∃ x : I → ℂ, A = vecMulVec x (star x) := by
  obtain ⟨i, hi⟩ : ∃ i, A i i ≠ 0 := by
    by_contra! e
    have ht := h.2
    simp [Matrix.trace, e] at ht
  have hn := Complex.nonneg_iff.mp (h.1.diag_nonneg (i := i))
  let t : ℂ := (Real.sqrt (A i i).re : ℝ)
  have ht : t * star t = A i i := by
    dsimp [t]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hn.1]
    exact Complex.ext rfl hn.2
  refine ⟨fun j => A j i / t, ?_⟩
  apply Matrix.ext
  intro j k
  have he : (A.submatrix ![j,i] ![k,i]).det = 0 := by
    by_contra e
    have := rankMinor _ _ _ e
    omega
  rw [Matrix.det_fin_two] at he
  change A j k * A i i - A j i * A i k = 0 at he
  rw [Matrix.vecMulVec_apply, Pi.star_apply]
  simp only [star_div₀, h.1.isHermitian.apply, div_mul_div_comm, ht]
  exact (eq_div_iff hi).mpr (sub_eq_zero.mp he)

theorem rankFloor (A : Sq (I × J)) (ha : IsDensityMatrix A)
    (hn : ¬ (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose A))).PosSemidef) :
    2 ≤ A.rank := by
  by_contra! hr
  obtain ⟨x, rfl⟩ := oneRay A ha (by omega)
  exact hn (purePositive x)

theorem rankUpper : rho.rank ≤ 2 := by
  let M : Matrix D (Fin 2) ℂ := of fun i j =>
    ![(v 0 2 2 0 0 0 i : ℂ), (v 1 0 0 0 2 1 i : ℂ)] j
  have hx : rho = ((1/14 : ℂ) • M) * Mᴴ := by
    rw [Matrix.smul_mul]
    apply Matrix.ext
    intro i j
    unfold rho scaled cx R ray
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, nsmul_eq_mul, Nat.cast_id,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [M]
    ring
  rw [hx]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

omit [DecidableEq I] in
theorem padRank (f : I ↪ J) (A : Sq I) : (pad f A).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem sharpRank (m n : ℕ) (h : 2 ≤ m ∧ 3 ≤ n ∨ 3 ≤ m ∧ 2 ≤ n) :
    ∃ σ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, IsDensityMatrix σ ∧ σ.rank = 2 ∧
      ¬ (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  rcases h with h | h
  · have p := example23.lift (Fin.castLEEmb h.1) (Fin.castLEEmb h.2)
    exact ⟨_, p.density, le_antisymm ((padRank _ _).trans rankUpper)
      (rankFloor _ p.density p.failure), p.failure⟩
  · have p := example23.flip.lift (Fin.castLEEmb h.1) (Fin.castLEEmb h.2)
    have hu : (flipM rho).rank ≤ 2 := (Matrix.rank_submatrix_le _ _ _).trans rankUpper
    exact ⟨_, p.density, le_antisymm ((padRank _ _).trans hu)
      (rankFloor _ p.density p.failure), p.failure⟩
end OpenQuantumProblem18

namespace OpenQuantumProblem18

open scoped Kronecker
namespace Qubit
abbrev Q := Fin 2
abbrev F := Q × Q
abbrev V := F → ℂ
abbrev M := Sq F
abbrev L2 := Sq Q
abbrev aa : F := (0,0)
abbrev ab : F := (0,1)
abbrev ba : F := (1,0)
abbrev bb : F := (1,1)
def col4 (x y z w : ℂ) : V := fun i => ![![x,y],![z,w]] i.1 i.2
def pair (a b : ℝ) := col4 a 0 0 (-↑b)
def outer (v : V) := vecMulVec v (star v)
def mat (v : V) : L2 := of fun i j => v (j,i)

theorem rePos {x : ℝ} (h : 0 ≤ x) : 0 ≤ (x : ℂ) := Complex.nonneg_iff.mpr ⟨h,rfl⟩
theorem cpos {z : ℂ} (h : 0 ≤ z) : z = z.re := Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm

theorem mulInner (A : M) (v w : V) : star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ Aᴴ *ᵥ w := by
  rw [star_mulVec, dotProduct_mulVec]

theorem sum4 (v : V) : (∑ i, v i) = v aa + v ab + (v ba + v bb) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

theorem dot4 (v w : V) : v ⬝ᵥ w = v aa * w aa + v ab * w ab + (v ba * w ba + v bb * w bb) :=
  sum4 _

theorem cases4 (i : F) : i = aa ∨ i = ab ∨ i = ba ∨ i = bb := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

theorem ptProduct (A : M) (h : A.PosSemidef) (x y : Q → ℂ) :
    0 ≤ star (fun i : F => x i.1 * y i.2) ⬝ᵥ partialTranspose A *ᵥ (fun i : F => x i.1 * y i.2) := by
  convert h.dotProduct_mulVec_nonneg (fun i : F => x i.1 * star (y i.2)) using 1
  simp only [dot4, mulVec, Pi.star_apply, partialTranspose, aa, ab, ba, bb, star_mul, star_star]
  ring

theorem ptSingular (A : M) (h : A.PosSemidef) (v : V) (hv : (mat v).det = 0) :
    0 ≤ star v ⬝ᵥ partialTranspose A *ᵥ v := by
  rw [Matrix.det_fin_two] at hv
  change v aa * v bb - v ba * v ab = 0 at hv
  obtain ⟨x,y,hxy⟩ : ∃ x y : Q → ℂ, v = fun i : F => x i.1 * y i.2 := by
    by_cases ha : v aa = 0
    · have ht : v ba = 0 ∨ v ab = 0 := mul_eq_zero.mp (by rw [ha,zero_mul] at hv; exact (neg_eq_zero.mp (by simpa using hv)))
      rcases ht with hb | hb
      · refine ⟨![v ab,v bb],![0,1],?_⟩
        funext i; rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [ha,hb,aa,ab,ba,bb] at *
      · refine ⟨![0,1],![v ba,v bb],?_⟩
        funext i; rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [ha,hb,aa,ab,ba,bb] at *
    · refine ⟨![v aa,v ba],![1,v ab / v aa],?_⟩
      funext i; rcases cases4 i with rfl|rfl|rfl|rfl
      · exact (mul_one _).symm
      · exact (mul_div_cancel₀ _ ha).symm
      · exact (mul_one _).symm
      · change v bb = v ba * (v ab / v aa)
        rw [← mul_div_assoc, eq_div_iff ha, mul_comm]; exact sub_eq_zero.mp hv
  rw [hxy]; exact ptProduct A h x y


/- The negative mode has full Schmidt rank. Every affine line in its direction
   meets the determinant-zero quadric, even through a vector in its complement. -/
theorem detLine (w v : V) (hv : (mat v).det ≠ 0) :
    ∃ t : ℂ, (mat (w + t • v)).det = 0 := by
  let a := (mat v).det
  let b := w aa * v bb + w bb * v aa - w ba * v ab - w ab * v ba
  let c := (mat w).det
  have ha : a ≠ 0 := hv
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (n := 2) (by decide)
  let t := (z-b)/(2*a)
  refine ⟨t,?_⟩
  calc
    (mat (w + t • v)).det = a*t^2 + b*t + c := by
      simp only [a,b,c,mat,det_fin_two,of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,aa,ab,ba,bb]
      ring
    _ = 0 := by
      unfold t
      field_simp
      linear_combination hz

theorem unitMode (X : M) (hx : X.IsHermitian) (hn : ¬ X.PosSemidef) :
    ∃ (l : ℝ) (v : V), 0 < l ∧ star v ⬝ᵥ v = 1 ∧ X *ᵥ v = (-(l:ℂ)) • v := by
  rw [hx.posSemidef_iff_eigenvalues_nonneg, Pi.le_def] at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨-hx.eigenvalues i, (hx.eigenvectorBasis i).ofLp,neg_pos.mpr hi,?_,?_⟩
  · have hu : (hx.eigenvectorUnitary : M)ᴴ * (hx.eigenvectorUnitary : M) = 1 := hx.eigenvectorUnitary.property.1
    have e := congrFun (congrFun hu i) i
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,hx.eigenvectorUnitary_apply] at e
    exact e
  · simpa only [Complex.ofReal_neg,neg_neg,Pi.smul_def,Complex.real_smul,smul_eq_mul] using hx.mulVec_eigenvectorBasis i

theorem detMode {A : M} (ha : A.PosSemidef) {l : ℝ} (hl : 0 < l) {v : V}
    (hu : star v ⬝ᵥ v = 1) (hv : partialTranspose A *ᵥ v = (-(l:ℂ)) • v) :
    (mat v).det ≠ 0 := by
  intro hs
  have H := ptSingular A ha v hs
  rw [hv,dotProduct_smul,hu,smul_eq_mul,mul_one] at H
  have hh := (Complex.nonneg_iff.mp H).1
  simp only [Complex.neg_re,Complex.ofReal_re] at hh
  linarith

theorem orthoPositive {A : M} (ha : A.PosSemidef) {l : ℝ} (hl : 0 < l) {v : V}
    (hu : star v ⬝ᵥ v = 1) (hv : partialTranspose A *ᵥ v = (-(l:ℂ)) • v)
    (w : V) (hw : star v ⬝ᵥ w = 0) : 0 ≤ star w ⬝ᵥ partialTranspose A *ᵥ w := by
  obtain ⟨t,ht⟩ := detLine w v (detMode ha hl hu hv)
  have hp := ptSingular A ha _ ht
  have h1 : star w ⬝ᵥ v = 0 := by rw [Matrix.star_dotProduct,hw,star_zero]
  have h2 : star v ⬝ᵥ partialTranspose A *ᵥ w = 0 := by
    rw [← (ptHerm ha.isHermitian).eq, ← mulInner,hv,star_smul,smul_dotProduct,hw,smul_zero]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,hv,star_add,star_smul,add_dotProduct,
    dotProduct_add,smul_dotProduct,dotProduct_smul,h1,h2,hu,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero] at hp
  apply hp.trans
  exact le_of_sub_nonneg (by
    convert mul_nonneg (star_mul_self_nonneg t) (rePos hl.le) using 1
    ring)

theorem modulusMode {A : M} (ha : A.PosSemidef) {l : ℝ} (hl : 0 < l) {v : V}
    (hu : star v ⬝ᵥ v = 1) (hv : partialTranspose A *ᵥ v = (-(l:ℂ)) • v) :
    cfc (fun t : ℝ => |t|) (partialTranspose A) = partialTranspose A + (2*(l:ℂ)) • outer v := by
  let X := partialTranspose A
  have hx : X.IsHermitian := ptHerm ha.isHermitian
  have hp := posSemidef_vecMulVec_self_star v
  have hXV : X * outer v = (-(l:ℂ)) • outer v := by
    unfold outer; rw [Matrix.mul_vecMulVec,hv,Matrix.smul_vecMulVec]
  have hVX : outer v * X = (-(l:ℂ)) • outer v := by
    have e := congrArg Matrix.conjTranspose hXV
    change (X * vecMulVec v (star v))ᴴ = ((-(l:ℂ)) • vecMulVec v (star v))ᴴ at e
    simpa only [outer,Matrix.conjTranspose_mul,hx.eq,hp.isHermitian.eq,Matrix.conjTranspose_smul,
      star_neg,Complex.star_def,Complex.conj_ofReal] using e
  have hVV : outer v * outer v = outer v := by
    unfold outer; rw [Matrix.vecMulVec_mul_vecMulVec,hu,one_smul]
  apply cfcCert hx
  · suffices H : (X + (l:ℂ) • outer v).PosSemidef by
      rw [two_mul,add_smul,← add_assoc]; exact H.add (hp.smul (rePos hl.le))
    have ph : (X + (l:ℂ) • outer v).IsHermitian := hx.add (hp.smul (rePos hl.le)).isHermitian
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨ph,fun x => ?_⟩
    let s := star v ⬝ᵥ x
    have hw : star v ⬝ᵥ (x - s • v) = 0 := by rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self]
    have ht := orthoPositive ha hl hu hv _ hw
    have e : star v ⬝ᵥ X *ᵥ x = -(l:ℂ) * s := by
      rw [← hx.eq, ← mulInner, hv,star_smul,smul_dotProduct,star_neg,Complex.star_def,Complex.conj_ofReal]; rfl
    have ex : outer v *ᵥ x = s • v := by
      rw [outer,vecMulVec_mulVec]; funext i; exact mul_comm _ _
    change 0 ≤ star (x - s • v) ⬝ᵥ X *ᵥ (x - s • v) at ht
    change X *ᵥ v = (-(l:ℂ)) • v at hv
    convert ht using 1
    simp only [star_sub,star_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,hv,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,Matrix.add_mulVec,Matrix.smul_mulVec,ex,dotProduct_add,e,hu,smul_eq_mul]
    ring
  · change (X + (2*(l:ℂ)) • outer v) * (X + (2*(l:ℂ)) • outer v) = X * X
    rw [add_mul,mul_add,mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      hVV,hVX,hXV,smul_smul,smul_smul]
    module


/- Diagonalize just XᴴX. Full rank allows division by the two signed singular
   values and avoids any extension of partial isometries. -/
theorem signedSVD (X : L2) (hx : X.det ≠ 0) :
    ∃ (U W : L2) (a b : ℝ), Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ 0 < a ∧ 0 < b ∧
      Uᴴ * X * W = diagonal ![(a:ℂ),-(b:ℂ)] := by
  have hp := posSemidef_conjTranspose_mul_self X
  let h := hp.isHermitian
  let W : L2 := h.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := h.eigenvectorUnitary.property.1
  have ht : Wᴴ * (Xᴴ * X) * W = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] at he
    exact he
  have hd : (Wᴴ * (Xᴴ * X) * W).det ≠ 0 := by
    rw [det_mul,det_mul,det_mul,det_conjTranspose,det_conjTranspose]
    have hwd := Matrix.det_ne_zero_of_left_inverse hw
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hwd) (mul_ne_zero (star_ne_zero.mpr hx) hx)) hwd
  rw [ht,Matrix.det_diagonal,Fin.prod_univ_two] at hd
  have h0 : 0 < h.eigenvalues 0 := lt_of_le_of_ne (hp.eigenvalues_nonneg 0) (by
    intro he; apply hd; rw [← he,Complex.ofReal_zero,zero_mul])
  have h1 : 0 < h.eigenvalues 1 := lt_of_le_of_ne (hp.eigenvalues_nonneg 1) (by
    intro he; apply hd; rw [← he,Complex.ofReal_zero,mul_zero])
  let a := Real.sqrt (h.eigenvalues 0)
  let b := Real.sqrt (h.eigenvalues 1)
  have ha : 0 < a := Real.sqrt_pos.mpr h0
  have hb : 0 < b := Real.sqrt_pos.mpr h1
  let d : Q → ℂ := ![(a:ℂ),-(b:ℂ)]
  let D := diagonal d
  let G := diagonal (fun i => (d i)⁻¹)
  have hGD : G * D = 1 := by
    unfold G D; rw [diagonal_mul_diagonal, ← diagonal_one (n := Q)]
    congr 1; funext i; apply inv_mul_cancel₀
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr ha.ne'
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb.ne')
  have hG : Gᴴ = G := by
    rw [show G = diagonal (fun i => (d i)⁻¹) from rfl,diagonal_conjTranspose]
    congr 1; funext i; fin_cases i <;> simp [d]
  have hD : Wᴴ * (Xᴴ * X) * W = D * D := by
    rw [ht,show D = diagonal d from rfl,diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i
    · change (h.eigenvalues 0 : ℂ) = (a:ℂ) * a
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
    · change (h.eigenvalues 1 : ℂ) = -(b:ℂ) * -b
      rw [neg_mul_neg,← Complex.ofReal_mul,Real.mul_self_sqrt h1.le]
  let U := X * W * G
  have hU : Uᴴ * X * W = D := by
    unfold U
    rw [conjTranspose_mul,conjTranspose_mul,hG]
    calc
      _ = G * (Wᴴ * (Xᴴ * X) * W) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hD,← Matrix.mul_assoc,hGD,Matrix.one_mul]
  exact ⟨U,W,a,b,by rw [show Uᴴ * U = Uᴴ * (X * W * G) from rfl,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hU,mul_eq_one_comm.mp hGD],hw,ha,hb,hU⟩

theorem kUnit {U W : L2} (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1) :
    (U ⊗ₖ W)ᴴ * (U ⊗ₖ W) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,hu,hw,one_kronecker_one]

theorem conjUnit {U : L2} (hu : Uᴴ * U = 1) : (Uᴴᵀ)ᴴ * Uᴴᵀ = 1 := by
  have ht := congrArg Matrix.transpose hu
  rw [transpose_mul,transpose_one] at ht
  rw [show (Uᴴᵀ)ᴴ = Uᵀ by ext i j; simp [Matrix.conjTranspose_apply]]; exact ht

theorem pairedSVD {v : V} (hu : star v ⬝ᵥ v = 1) (hd : (mat v).det ≠ 0) :
    ∃ (U W : L2) (a b : ℝ), Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ 0 < a ∧ 0 < b ∧
      a^2+b^2=1 ∧ (U ⊗ₖ W)ᴴ *ᵥ v = pair a b := by
  obtain ⟨C,B,a,b,hC,hB,ha,hb,hs⟩ := signedSVD (mat v) hd
  let U := Bᴴᵀ
  have hU : Uᴴ * U = 1 := conjUnit hB
  have e : (U ⊗ₖ C)ᴴ *ᵥ v = pair a b := by
    conv_lhs => rhs; rw [show v = (mat v).vec from rfl]
    rw [conjTranspose_kronecker,kronecker_mulVec_vec,show Uᴴᵀ = B by ext i j; simp [U,Matrix.conjTranspose_apply],hs]
    funext i; rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [vec,pair,col4]
  refine ⟨U,C,a,b,hU,hC,ha,hb,?_,e⟩
  have he : star (pair a b) ⬝ᵥ pair a b = 1 := by
    rw [← e,mulInner,conjTranspose_conjTranspose,mulVec_mulVec,mul_eq_one_comm.mp (kUnit hU hC),one_mulVec,hu]
  apply Complex.ofReal_injective
  simp only [dot4,pair,col4,aa,ab,ba,bb,Pi.star_apply] at he
  simpa [sq] using he


theorem kPT (U W : L2) (A : M) :
    partialTranspose ((U ⊗ₖ Wᴴᵀ)ᴴ * A * (U ⊗ₖ Wᴴᵀ)) =
      (U ⊗ₖ W)ᴴ * partialTranspose A * (U ⊗ₖ W) := by
  have hprod (P A : M) (i j : F) : (Pᴴ * A * P) i j =
      ∑ k : F, ∑ l : F, star (P l i) * A l k * P k j := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply,Finset.sum_mul]
    rfl
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  change ((U ⊗ₖ Wᴴᵀ)ᴴ * A * (U ⊗ₖ Wᴴᵀ)) (a,d) (c,b) = _
  rw [hprod,hprod]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => ∑ l, star ((U ⊗ₖ W) (k,l) (a,b)) * partialTranspose A (k,l) (i,j) * (U ⊗ₖ W) (i,j) (c,d))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [kronecker_apply,transpose_apply,conjTranspose_apply,partialTranspose,star_mul,star_star]
  ring

theorem kOuter (P : M) (v : V) : Pᴴ * outer v * P = outer (Pᴴ *ᵥ v) := by
  unfold outer; rw [mul_vecMulVec,vecMulVec_mul,star_mulVec,conjTranspose_conjTranspose]

theorem undo (A P : M) (h : Pᴴ * P = 1) (hp : (Pᴴ * A * P).PosSemidef) : A.PosSemidef := by
  have ht := hp.mul_mul_conjTranspose_same P
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp h,Matrix.one_mul,
    Matrix.mul_assoc,mul_eq_one_comm.mp h,Matrix.mul_one] at ht

theorem ptAdd (A B : M) (t : ℂ) :
    partialTranspose (A + t • B) = partialTranspose A + t • partialTranspose B := rfl


/- A trace and determinant certificate on the two endpoint coordinates. -/
theorem testTwo (A : L2) (h : A.IsHermitian) (ht : 0 ≤ A.trace) (hd : 0 ≤ A.det) : A.PosSemidef := by
  rw [h.trace_eq_sum_eigenvalues,Fin.sum_univ_two] at ht
  rw [h.det_eq_prod_eigenvalues,Fin.prod_univ_two] at hd
  change 0 ≤ (h.eigenvalues 0 : ℂ) + (h.eigenvalues 1 : ℂ) at ht
  change 0 ≤ (h.eigenvalues 0 : ℂ) * (h.eigenvalues 1 : ℂ) at hd
  rw [← Complex.ofReal_add] at ht
  rw [← Complex.ofReal_mul] at hd
  have tr : 0 ≤ h.eigenvalues 0 + h.eigenvalues 1 := (Complex.nonneg_iff.mp ht).1
  have de : 0 ≤ h.eigenvalues 0 * h.eigenvalues 1 := (Complex.nonneg_iff.mp hd).1
  rw [h.posSemidef_iff_eigenvalues_nonneg]
  intro i; fin_cases i
  · change 0 ≤ h.eigenvalues 0
    by_contra! he
    exact (not_lt_of_ge de) (mul_neg_of_neg_of_pos he (by linarith))
  · change 0 ≤ h.eigenvalues 1
    by_contra! he
    exact (not_lt_of_ge de) (mul_neg_of_pos_of_neg (by linarith) he)

def errBlock (B : L2) (q l d e : ℝ) : L2 :=
  diagonal ![((q*l*(1+d+d^2):ℝ):ℂ),((q*l*(1-d+d^2):ℝ):ℂ)] - (e:ℂ) • B

theorem errPos {B : L2} (hB : B.PosSemidef) (t l d q e : ℝ) (ht : 0 ≤ t) (hl : 0 < l)
    (hq : q = t+l*d^2) (he : e = l*(1-d^2))
    (h0 : B 0 0 = (((t+l*d)/2:ℝ):ℂ)) (h1 : B 1 1 = (((t-l*d)/2:ℝ):ℂ)) :
    (errBlock B q l d e).PosSemidef := by
  have hq' : 0 ≤ q := by rw [hq]; positivity
  apply testTwo
  · apply Matrix.IsHermitian.sub
    · rw [Matrix.IsHermitian,diagonal_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp
    · exact hB.isHermitian.smul (by simp [IsSelfAdjoint])
  · have h : (errBlock B q l d e).trace =
        ((l*(2*d^4*l+2*d^2*l+3*d^2*t+t):ℝ):ℂ) := by
      rw [trace_fin_two]; simp only [errBlock,Matrix.sub_apply,diagonal_apply_eq,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.smul_apply,smul_eq_mul,h0,h1,hq,he]
      push_cast; ring
    rw [h]; apply rePos; positivity
  · have h : (errBlock B q l d e).det = (e:ℂ)^2*B.det +
        ((l^2*d^2*q*(d^4*l+2*d^2*t+2*l+t):ℝ):ℂ) := by
      rw [det_fin_two,det_fin_two]
      simp only [errBlock,Matrix.sub_apply,diagonal_apply_eq,
        diagonal_apply_ne _ (by decide : (0:Q) ≠ 1),diagonal_apply_ne _ (by decide : (1:Q) ≠ 0),
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.smul_apply,smul_eq_mul,h0,h1,hq,he]
      push_cast; ring
    rw [h,← Complex.ofReal_pow]
    exact add_nonneg (mul_nonneg (rePos (sq_nonneg _)) hB.det_nonneg) (rePos (by positivity))

def scale (z : V) (A : M) : M := diagonal z * A * (diagonal z)ᴴ

theorem scaleEntry (z : V) (A : M) (i j : F) : scale z A i j = z i * A i j * star (z j) := by
  rw [scale,diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]

theorem scalePos (z : V) {A : M} (ha : A.PosSemidef) : (scale z A).PosSemidef :=
  ha.mul_mul_conjTranspose_same _

theorem unscale {z : V} (hz : ∀ i, z i ≠ 0) {A : M} (ha : (scale z A).PosSemidef) :
    A.PosSemidef := by
  have h := scalePos (fun i => (z i)⁻¹) ha
  convert h using 1
  apply Matrix.ext
  intro i j
  rw [scaleEntry,scaleEntry,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (hz i),one_mul,
    mul_assoc,← star_mul,inv_mul_cancel₀ (hz j),star_one,mul_one]

def rev (i : F) : F := if i = aa then bb else if i = bb then aa else i
def mirror (S : M) := Sᵀ.submatrix rev rev
def ends : Q → F := ![aa,bb]
def corner (S : M) := S.submatrix ends ends
def embed (B : L2) : M := scale (col4 1 0 0 1) (B.submatrix Prod.fst Prod.fst)
def changeSign (S : M) := scale (col4 0 1 (-1) 0) S

theorem rescale {A : M} {r : ℝ} (hr : 0 < r) (h : ((r:ℂ) • A).PosSemidef) : A.PosSemidef := by
  have hp := h.smul (rePos (inv_nonneg.mpr hr.le))
  rwa [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr.ne',Complex.ofReal_one,one_smul] at hp


/- Preserve both cross rows by conjugating and reflecting the endpoint block. -/
structure Gauge (S H : M) (r c l d t : ℝ) : Prop where
  pos : S.PosSemidef
  hr : 0 < r
  hl : 0 < l
  ht : 0 ≤ t
  norm : 4*r^2 = 1-d^2
  balance : 2*r*c = t+l
  m : S aa aa = (((t-l*d)/2 : ℝ):ℂ)
  n : S bb bb = (((t+l*d)/2 : ℝ):ℂ)
  z : S ab ba = (c:ℂ)
  z' : S ba ab = (c:ℂ)
  relation : ∀ i j, H i j = mirror S i j +
    (if i = aa ∧ j = aa then ((l*(1+d+d^2) : ℝ):ℂ)
    else if i = bb ∧ j = bb then ((l*(1-d+d^2) : ℝ):ℂ)
    else if (i = ab ∧ j = ba) ∨ (i = ba ∧ j = ab) then -((4*l*r : ℝ):ℂ)
    else 0)

theorem mirPos {S : M} (h : S.PosSemidef) : (mirror S).PosSemidef := h.transpose.submatrix _

theorem residual {S H : M} {r c l d t : ℝ} (g : Gauge S H r c l d t) (q e : ℝ)
    (hq : q = t+l*d^2) (he : e = l*(1-d^2)) :
    (embed (errBlock (corner (mirror S)) q l d e)).PosSemidef := by
  apply scalePos
  apply Matrix.PosSemidef.submatrix
  apply errPos ((mirPos g.pos).submatrix ends) t l d q e g.ht g.hl hq he
  · exact g.n
  · exact g.m


def pq (p q : ℝ) := col4 p q q p

set_option maxHeartbeats 1600000 in
theorem splitGauge {S H : M} {r c l d t : ℝ} (g : Gauge S H r c l d t) (p q e : ℝ)
    (hp : p = q+e) (hc : p*(4*l*r)=2*e*c) :
    (((p*q:ℝ):ℂ) • H) = scale (pq p q) (mirror S) +
      ((q*e:ℝ):ℂ) • changeSign S + (p:ℂ) • embed (errBlock (corner (mirror S)) q l d e) := by
  have hce := congrArg Complex.ofReal hc
  push_cast at hce
  have hp' := congrArg Complex.ofReal hp
  push_cast at hp'
  have hao : mirror S ab ba = (c:ℂ) := g.z'
  have hbo : mirror S ba ab = (c:ℂ) := g.z
  have haa : mirror S ab ab = S ab ab := rfl
  have hbb : mirror S ba ba = S ba ba := rfl
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,g.relation]
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pq,embed,changeSign,scaleEntry,
      Matrix.submatrix_apply,errBlock,corner,Matrix.sub_apply,Matrix.diagonal_apply,ends,
      col4,aa,ab,ba,bb,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] <;>
    simp
  all_goals try rw [hao,g.z]
  all_goals try rw [hbo,g.z']
  all_goals try rw [haa]
  all_goals try rw [hbb]
  all_goals first | ring1 | (rw [hp']; ring1) | (rw [hp'] at hce ⊢; linear_combination -(q:ℂ)*hce)

theorem zeroColumn {S : M} (h : S.PosSemidef) {i : F} (hi : S i i = 0) (j : F) : S j i = 0 := by
  have hz : star (Pi.single i (1:ℂ)) ⬝ᵥ S *ᵥ Pi.single i (1:ℂ) = 0 := by
    simp [Matrix.mulVec_single,dotProduct,Pi.single_apply,hi]
  have he := congrFun (h.dotProduct_mulVec_zero_iff.mp hz) j
  simpa [Matrix.mulVec_single] using he

set_option maxHeartbeats 1600000 in
theorem edgeGauge {S H : M} {r c l d t : ℝ} (g : Gauge S H r c l d t) (ht : t = 0) (hd : d = 0) :
    H.PosSemidef := by
  have ha : S aa aa = 0 := by rw [g.m,hd,ht]; norm_num
  have hb : S bb bb = 0 := by rw [g.n,hd,ht]; norm_num
  have za := zeroColumn g.pos ha
  have zb := zeroColumn g.pos hb
  have za' (j : F) : S aa j = 0 := by rw [← g.pos.isHermitian.apply,za,star_zero]
  have zb' (j : F) : S bb j = 0 := by rw [← g.pos.isHermitian.apply,zb,star_zero]
  have hc : 4*l*r = 2*c := by
    have Hn := g.norm; rw [hd] at Hn
    have Hc := g.balance; rw [ht] at Hc
    linear_combination 2*c*Hn - 4*r*Hc
  let z := col4 1 0 0 1
  have hp : (diagonal z).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i; rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [z,col4]
  suffices he : H = changeSign S + (l:ℂ) • diagonal z by
    rw [he]; exact (scalePos _ g.pos).add (hp.smul (rePos g.hl.le))
  apply Matrix.ext
  intro i j
  rw [g.relation,hd,hc]
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
    simp [changeSign,scaleEntry,mirror,rev,z,col4,aa,ab,ba,bb]
  all_goals simp only [za,zb,za',zb',g.z,g.z']
  all_goals ring

theorem gaugePositive {S H : M} {r c l d t : ℝ} (g : Gauge S H r c l d t) : H.PosSemidef := by
  let p := t+l
  let q := t+l*d^2
  let e := l*(1-d^2)
  have ht := g.ht
  have hl := g.hl
  have hp : 0 < p := by unfold p; positivity
  have he : 0 ≤ e := by unfold e; rw [← g.norm]; positivity
  by_cases hq : 0 < q
  · have hpc : p = q+e := by unfold p q e; ring
    have hc : p*(4*l*r) = 2*e*c := by
      change (t+l)*(4*l*r) = 2*(l*(1-d^2))*c
      rw [← g.balance,← g.norm]; ring
    apply rescale (mul_pos hp hq)
    rw [splitGauge g p q e hpc hc]
    exact ((scalePos _ (mirPos g.pos)).add ((scalePos _ g.pos).smul (rePos (mul_nonneg hq.le he)))).add
      ((residual g q e rfl rfl).smul (rePos hp.le))
  · have ht' : t = 0 := by
      unfold q at hq; nlinarith [mul_nonneg hl.le (sq_nonneg d)]
    have hd : d = 0 := by
      unfold q at hq; rw [ht',zero_add] at hq
      by_contra h; exact hq (mul_pos hl (sq_pos_of_ne_zero h))
    exact edgeGauge g ht' hd


def weights (a b : ℝ) := col4 a 1 1 b

theorem entryMode {A : M} {l a b : ℝ} (hv : partialTranspose A *ᵥ pair a b = (-(l:ℂ)) • pair a b)
    (i : F) : A (i.1,0) (0,i.2) * (a:ℂ) - A (i.1,1) (1,i.2) * (b:ℂ) = -(l:ℂ) * pair a b i := by
  have h := congrFun hv i
  change ((partialTranspose A i) ⬝ᵥ pair a b) = -(l:ℂ) * pair a b i at h
  rw [dot4] at h
  simpa [pair,partialTranspose,col4,aa,ab,ba,bb,sub_eq_add_neg] using h

theorem realMiddle {A : M} (hp : A.PosSemidef) {l a b : ℝ} (hb : 0 < b)
    (hv : partialTranspose A *ᵥ pair a b = (-(l:ℂ)) • pair a b) :
    ∃ c : ℝ, A ab ba = (c:ℂ) ∧ A ba ab = (c:ℂ) := by
  have he : A aa aa * (a:ℂ) - A ab ba * (b:ℂ) = -(l:ℂ)*a := entryMode hv aa
  let c := ((A aa aa).re + l)*a/b
  have h : A ab ba = (c:ℂ) := by
    unfold c; push_cast; rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hb.ne')]
    rw [← cpos (hp.diag_nonneg (i := aa))]
    linear_combination -he
  refine ⟨c,h,?_⟩
  rw [← hp.isHermitian.apply ba ab,h,Complex.star_def,Complex.conj_ofReal]

set_option maxHeartbeats 1200000 in
theorem toGauge {A : M} (hp : A.PosSemidef) {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hn : a^2+b^2=1) (hv : partialTranspose A *ᵥ pair a b = (-(l:ℂ)) • pair a b) :
    ∃ c : ℝ, Gauge (scale (weights a b) A)
      (scale (weights a b) (A + (4*(l:ℂ)) • partialTranspose (outer (pair a b))))
      (a*b) c l (a^2-b^2) (2*(a*b)*c-l) := by
  obtain ⟨c,hc,hc'⟩ := realMiddle hp hb hv
  have h0 : A aa aa * (a:ℂ) - A ab ba * (b:ℂ) = -(l:ℂ)*a := entryMode hv aa
  have h1 : A ba ab * (a:ℂ) - A bb bb * (b:ℂ) = -(l:ℂ)* -b := entryMode hv bb
  have h2 : A aa ab * (a:ℂ) - A ab bb * (b:ℂ) = -(l:ℂ)*0 := entryMode hv ab
  have h3 : A ba aa * (a:ℂ) - A bb ba * (b:ℂ) = -(l:ℂ)*0 := entryMode hv ba
  rw [hc] at h0
  rw [hc'] at h1
  have h4 := congrArg star h2
  have h5 := congrArg star h3
  simp only [star_sub,star_mul,hp.isHermitian.apply,star_zero,star_neg,Complex.star_def,
    Complex.conj_ofReal] at h4 h5
  have Hn := congrArg Complex.ofReal hn
  push_cast at Hn
  let S := scale (weights a b) A
  let t := 2*(a*b)*c-l
  let d := a^2-b^2
  have hm : S aa aa = (((t-l*d)/2 : ℝ):ℂ) := by
    rw [show S = scale (weights a b) A from rfl,scaleEntry]
    change (a:ℂ) * A aa aa * star (a:ℂ) = _
    rw [Complex.star_def,Complex.conj_ofReal]
    unfold t d; push_cast
    linear_combination (a:ℂ)*h0 - (l:ℂ)/2*Hn
  have hn' : S bb bb = (((t+l*d)/2 : ℝ):ℂ) := by
    rw [show S = scale (weights a b) A from rfl,scaleEntry]
    change (b:ℂ) * A bb bb * star (b:ℂ) = _
    rw [Complex.star_def,Complex.conj_ofReal]
    unfold t d; push_cast
    linear_combination -(b:ℂ)*h1 - (l:ℂ)/2*Hn
  have hs : S.PosSemidef := scalePos _ hp
  have ht : 0 ≤ t := by
    have e := add_nonneg (hs.diag_nonneg (i := aa)) (hs.diag_nonneg (i := bb))
    rw [hm,hn',← Complex.ofReal_add,show (t-l*d)/2+(t+l*d)/2 = t by ring] at e
    exact (Complex.nonneg_iff.mp e).1
  refine ⟨c,hs,mul_pos ha hb,hl,ht,?_,by ring,hm,hn',?_,?_,?_⟩
  · linear_combination (a^2+b^2+1)*hn
  · rw [scaleEntry]; change 1 * A ab ba * star (1:ℂ) = _; simp [hc]
  · rw [scaleEntry]; change 1 * A ba ab * star (1:ℂ) = _; simp [hc']
  · intro i j
    rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
      simp [mirror,rev,scaleEntry,weights,aa,ab,ba,bb,partialTranspose,outer,vecMulVec_apply,pair,col4]
    all_goals try rw [hc,hc']
    all_goals first | ring1 | linear_combination h2 | linear_combination -h2 | linear_combination h3 |
      linear_combination -h3 | linear_combination h4 | linear_combination -h4 | linear_combination h5 |
      linear_combination -h5 |
      linear_combination (a:ℂ)*h0 + (b:ℂ)*h1 + (l:ℂ)*(3*(a:ℂ)^2-(b:ℂ)^2+1)*Hn |
      linear_combination -(a:ℂ)*h0 - (b:ℂ)*h1 - (l:ℂ)*((a:ℂ)^2-3*(b:ℂ)^2-1)*Hn

theorem signedReflection {A : M} (hp : A.PosSemidef) {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hn : a^2+b^2=1) (hv : partialTranspose A *ᵥ pair a b = (-(l:ℂ)) • pair a b) :
    (A + (4*(l:ℂ)) • partialTranspose (outer (pair a b))).PosSemidef := by
  obtain ⟨_,g⟩ := toGauge hp hl ha hb hn hv
  apply unscale _ (gaugePositive g)
  intro i; rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [weights,col4,ha.ne',hb.ne']


theorem reflection {A : M} (hp : A.PosSemidef) {l : ℝ} (hl : 0 < l) {v : V}
    (hu : star v ⬝ᵥ v = 1) (hv : partialTranspose A *ᵥ v = (-(l:ℂ)) • v) :
    (A + (4*(l:ℂ)) • partialTranspose (outer v)).PosSemidef := by
  obtain ⟨U,W,a,b,hU,hW,ha,hb,hn,he⟩ := pairedSVD hu (detMode hp hl hu hv)
  let P := U ⊗ₖ W
  let C := U ⊗ₖ Wᴴᵀ
  have hP : P * Pᴴ = 1 := mul_eq_one_comm.mp (kUnit hU hW)
  have hc : Cᴴ * C = 1 := kUnit hU (conjUnit hW)
  have hpt : partialTranspose (Cᴴ * A * C) = Pᴴ * partialTranspose A * P := kPT U W A
  change Pᴴ *ᵥ v = pair a b at he
  have hx : partialTranspose (Cᴴ * A * C) *ᵥ pair a b = (-(l:ℂ)) • pair a b := by
    rw [hpt,← he,← mulVec_mulVec,mulVec_mulVec v P Pᴴ,hP,one_mulVec,← mulVec_mulVec,hv,mulVec_smul]
  have e : Cᴴ * partialTranspose (outer v) * C = partialTranspose (outer (pair a b)) := by
    have ee : partialTranspose (Cᴴ * partialTranspose (outer v) * C) = Pᴴ * outer v * P :=
      kPT U W (partialTranspose (outer v))
    rw [kOuter,he] at ee
    exact congrArg partialTranspose ee
  apply undo _ C hc
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,e]
  exact signedReflection (hp.conjTranspose_mul_mul_same C) hl ha hb hn hx

end Qubit
open Qubit

def bi (A : M) := partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose A))

/-- The ordinary operator bi-negativity dominates half the input. -/
theorem domination (A : M) (hp : A.PosSemidef) : ((2:ℂ) • bi A - A).PosSemidef := by
  have hh := ptHerm hp.isHermitian
  by_cases h : (partialTranspose A).PosSemidef
  · have hbi : bi A = A := by unfold bi; rw [cfcCert hh h rfl]; rfl
    rwa [hbi,two_smul,add_sub_cancel_right]
  obtain ⟨l,v,hl,hu,hv⟩ := unitMode _ hh h
  have hbi : bi A = A + (2*(l:ℂ)) • partialTranspose (outer v) := by
    unfold bi; rw [modulusMode hp hl hu hv,ptAdd]; rfl
  rw [hbi,smul_add,smul_smul,show (2:ℂ)*(2*l) = 4*l by ring,two_smul,add_right_comm,add_sub_cancel_right]
  exact reflection hp hl hu hv

theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  intro σ h
  have e := (domination σ h.1).add h.1
  rw [sub_add_cancel] at e
  apply rescale (A := bi σ) (r := 2) (by norm_num)
  simpa using e

end OpenQuantumProblem18
end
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


theorem exact_of_positive_part {R : M (I × J)} (hR : state R)
    (hP : (pt ((1 / 2 : ℝ) • (cfc (fun t : ℝ => |t|) (pt R) + pt R))).PosSemidef) :
    opt R = neg R := by
  apply le_antisymm _ (opt_ge_neg hR)
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hR.1.isHermitian
  have tx : X.trace = 1 := by rw [partialTranspose_trace]; exact hR.2
  let D := cfc (fun t : ℝ => |t|) X
  have hD_tr : D.trace.re = tn X := by
    unfold tn traceNorm D; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]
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
    exact hP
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

theorem positive_part_two {R : M (Fin 2 × Fin 2)} (hR : state R) :
    (pt ((1 / 2 : ℝ) • (cfc (fun t : ℝ => |t|) (pt R) + pt R))).PosSemidef := by
  have hp : (pt (cfc (fun t : ℝ => |t|) (pt R))).PosSemidef :=
    OpenQuantumProblem18.qubit_binegativity R hR
  exact (hp.add hR.1).smul (by norm_num : (0:ℝ) ≤ 1 / 2)

theorem two_qubit_equality {R : M (Fin 2 × Fin 2)} (hR : state R) : opt R = neg R :=
  exact_of_positive_part hR (positive_part_two hR)

def out (x : ι → ℂ) : M ι := vecMulVec x (star x)
lemma out_psd (x : ι → ℂ) : (out x).PosSemidef := posSemidef_vecMulVec_self_star x

theorem sharp_two_qubit : sharpConstant 2 2 = 1 := by
  let S : Set ℝ := {r : ℝ | ∃ R : M (Fin 2 × Fin 2), state R ∧ 0 < neg R ∧ r = opt R / neg R}
  have eq : ∀ r ∈ S, r = 1 := by
    rintro _ ⟨R,hr,hp,rfl⟩
    rw [two_qubit_equality hr, div_self hp.ne']
  have hn : S.Nonempty := by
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
    exact ⟨_,R,hR_state,hpos,rfl⟩
  obtain ⟨r,hr⟩ := hn
  have upper : ∀ r ∈ S, r ≤ 1 := fun r h => (eq r h).le
  change sSup S = 1
  exact le_antisymm (csSup_le ⟨r,hr⟩ upper) ((eq r hr).ge.trans (le_csSup ⟨1,upper⟩ hr))
end GanardiSharp
