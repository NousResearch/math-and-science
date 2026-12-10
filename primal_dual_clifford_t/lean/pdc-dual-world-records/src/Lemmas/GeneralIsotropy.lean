import Lemmas.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PdcDualRecords

open Matrix

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma boolToZ2_false : boolToZ2 false = 0 := rfl
lemma boolToZ2_true : boolToZ2 true = 1 := rfl
lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by cases a <;> cases b <;> decide
lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by cases a <;> cases b <;> decide
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

lemma boolToZ2_foldl_xor (l : List Nat) (f : Nat → Bool) (init : Bool) :
    boolToZ2 (l.foldl (fun acc x => xor acc (f x)) init) =
      boolToZ2 init + ∑ t : Fin l.length, boolToZ2 (f l[t]) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, boolToZ2_xor, List.length_cons, Fin.sum_univ_succ, add_assoc]
    rfl

lemma boolToZ2_symTensorAt (cols : List Nat) (u v w : Nat) :
    boolToZ2 (symTensorAt cols u v w) =
      ∑ t : Fin cols.length,
        boolToZ2 (bitAt cols[t] u) * boolToZ2 (bitAt cols[t] v) * boolToZ2 (bitAt cols[t] w) := by
  unfold symTensorAt
  rw [boolToZ2_foldl_xor]
  simp only [boolToZ2_false, zero_add, boolToZ2_and]

/-- General Isotropy Floor Theorem (non-pure-cubic):
    If `flatten_1(S)` has rank ≥ `rho` (certified by right-inverse `G` on `rho` pairs `(p k, q k)`)
    and the quadratic moment Gram matrix `Q[a,b] = S[a,a,b]` factors as `Q = U * V` through `Fin rQ`,
    then every parity decomposition of `S` has length `≥ 2 * rho - rQ`. -/
theorem general_isotropy_floor
    (m rho rQ : Nat)
    (target cols : List Nat)
    (h_sig : HasSameSignature m target cols)
    (p q : Fin rho → Fin m)
    (G : Fin rho → Fin m → ZMod 2)
    (h_inv : ∀ k l : Fin rho,
      ∑ a : Fin m, G l a * boolToZ2 (symTensorAt target a.val (p k).val (q k).val) =
        if k = l then 1 else 0)
    (U : Matrix (Fin m) (Fin rQ) (ZMod 2))
    (V : Matrix (Fin rQ) (Fin m) (ZMod 2))
    (h_Q : ∀ a b : Fin m,
      boolToZ2 (symTensorAt target a.val a.val b.val) = ∑ j : Fin rQ, U a j * V j b) :
    2 * rho - rQ ≤ cols.length := by
  let r := cols.length
  let A : Matrix (Fin r) (Fin m) (ZMod 2) :=
    Matrix.of fun t a => boolToZ2 (bitAt cols[t] a.val)
  have hS : ∀ u v w : Fin m,
      ∑ t : Fin r, A t u * A t v * A t w = boolToZ2 (symTensorAt target u.val v.val w.val) := by
    intro u v w
    rw [← h_sig u v w, boolToZ2_symTensorAt]
    rfl
  have h_dot : ∀ a b : Fin m, ∑ t : Fin r, A t a * A t b = ∑ j : Fin rQ, U a j * V j b := by
    intro a b
    have h1 : ∑ t : Fin r, A t a * A t b = ∑ t : Fin r, A t a * A t a * A t b := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zmod2_mul_self]
    rw [h1, hS a a b, h_Q a b]
  let L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := A.mulVecLin
  let L_adj : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := Aᵀ.mulVecLin
  let Qlin : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := (U * V).mulVecLin
  have h_comp : L_adj.comp L = Qlin := by
    apply LinearMap.ext; intro w; funext a
    simp only [LinearMap.comp_apply, L, L_adj, Qlin, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hL : ∑ t : Fin r, A t a * (A t b * w b) = (∑ t : Fin r, A t a * A t b) * w b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hL, h_dot a b, Finset.sum_mul]
  have h_rank_Q : Module.finrank (ZMod 2) (LinearMap.range Qlin) ≤ rQ := by
    have hfac : Qlin = U.mulVecLin.comp V.mulVecLin := by
      apply LinearMap.ext; intro w; funext a
      simp only [Qlin, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have hle1 : LinearMap.range Qlin ≤ LinearMap.range U.mulVecLin := by
      rw [hfac]; exact LinearMap.range_comp_le_range V.mulVecLin U.mulVecLin
    have hle2 : Module.finrank (ZMod 2) (LinearMap.range Qlin) ≤
        Module.finrank (ZMod 2) (LinearMap.range U.mulVecLin) := Submodule.finrank_mono hle1
    have hle3 : Module.finrank (ZMod 2) (LinearMap.range U.mulVecLin) ≤
        Module.finrank (ZMod 2) (Fin rQ → ZMod 2) := LinearMap.finrank_range_le U.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hle3
    omega
  let phi : LinearMap.range L →ₗ[ZMod 2] (Fin m → ZMod 2) := L_adj.domRestrict (LinearMap.range L)
  have h_phi_range : LinearMap.range phi = LinearMap.range Qlin := by
    rw [← h_comp]
    ext y
    simp only [phi, LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩; exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩; exact ⟨⟨L w, ⟨w, rfl⟩⟩, rfl⟩
  let incl : LinearMap.ker phi →ₗ[ZMod 2] LinearMap.ker L_adj :=
    { toFun := fun x => ⟨x.val.val, by
        have hx := x.property
        rw [LinearMap.mem_ker] at hx ⊢
        exact hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h_incl_inj : Function.Injective incl := by
    intro x y hxy
    have hval : x.val.val = y.val.val := congrArg (fun z : LinearMap.ker L_adj => z.val) hxy
    exact Subtype.ext (Subtype.ext hval)
  have h_ker_phi_le : Module.finrank (ZMod 2) (LinearMap.ker phi) ≤
      Module.finrank (ZMod 2) (LinearMap.ker L_adj) :=
    LinearMap.finrank_le_finrank_of_injective h_incl_inj
  have h_rn_phi : Module.finrank (ZMod 2) (LinearMap.range phi) +
      Module.finrank (ZMod 2) (LinearMap.ker phi) =
      Module.finrank (ZMod 2) (LinearMap.range L) :=
    LinearMap.finrank_range_add_finrank_ker phi
  have h_tr : Module.finrank (ZMod 2) (LinearMap.range L_adj) =
      Module.finrank (ZMod 2) (LinearMap.range L) := by
    simpa [L, L_adj, Matrix.rank] using Matrix.rank_transpose A
  have h_rn_adj : Module.finrank (ZMod 2) (LinearMap.range L_adj) +
      Module.finrank (ZMod 2) (LinearMap.ker L_adj) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker L_adj
    simpa [Module.finrank_pi] using h
  let M : Matrix (Fin rho) (Fin m) (ZMod 2) :=
    Matrix.of fun k a => boolToZ2 (symTensorAt target a.val (p k).val (q k).val)
  let F : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin rho → ZMod 2) := M.mulVecLin
  have hF_eq : ∀ (w : Fin m → ZMod 2) (k : Fin rho),
      F w k = ∑ t : Fin r, A t (p k) * A t (q k) * L w t := by
    intro w k
    simp only [F, L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    calc ∑ a : Fin m, boolToZ2 (symTensorAt target a.val (p k).val (q k).val) * w a
        = ∑ a : Fin m, (∑ t : Fin r, A t a * A t (p k) * A t (q k)) * w a := by
            refine Finset.sum_congr rfl fun a _ => ?_; rw [hS a (p k) (q k)]
      _ = ∑ a : Fin m, ∑ t : Fin r, (A t a * A t (p k) * A t (q k)) * w a := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
      _ = ∑ t : Fin r, ∑ a : Fin m, (A t a * A t (p k) * A t (q k)) * w a := Finset.sum_comm
      _ = ∑ t : Fin r, A t (p k) * A t (q k) * ∑ a : Fin m, A t a * w a := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have h_ker_le : LinearMap.ker L ≤ LinearMap.ker F := by
    intro w hw; rw [LinearMap.mem_ker] at hw ⊢; ext k; rw [hF_eq w k, hw]; simp
  let Gmat : Matrix (Fin m) (Fin rho) (ZMod 2) := Matrix.of fun a l => G l a
  have hF_surj : Function.Surjective F := by
    intro y; refine ⟨Gmat.mulVecLin y, ?_⟩; ext k
    simp only [F, M, Gmat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ l : Fin rho, ∑ a : Fin m, boolToZ2 (symTensorAt target a.val (p k).val (q k).val) * (G l a * y l)
        = ∑ l : Fin rho, y l * ∑ a : Fin m, G l a * boolToZ2 (symTensorAt target a.val (p k).val (q k).val) := by
            refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ l : Fin rho, y l * (if k = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_; rw [h_inv k l]
      _ = y k := by simp
  have h_range_F : Module.finrank (ZMod 2) (LinearMap.range F) = rho := by
    rw [LinearMap.range_eq_top.mpr hF_surj, finrank_top, Module.finrank_pi]; simp
  have h_rn_L : Module.finrank (ZMod 2) (LinearMap.range L) +
      Module.finrank (ZMod 2) (LinearMap.ker L) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker L; simpa [Module.finrank_pi] using h
  have h_rn_F : Module.finrank (ZMod 2) (LinearMap.range F) +
      Module.finrank (ZMod 2) (LinearMap.ker F) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker F; simpa [Module.finrank_pi] using h
  have h_ker_rank : Module.finrank (ZMod 2) (LinearMap.ker L) ≤
      Module.finrank (ZMod 2) (LinearMap.ker F) := Submodule.finrank_mono h_ker_le
  have h_rho_le_L : rho ≤ Module.finrank (ZMod 2) (LinearMap.range L) := by omega
  rw [h_phi_range] at h_rn_phi
  omega

def bitPow (x pow2 : Nat) : Bool := (x / pow2) % 2 == 1

lemma bitAt_eq_bitPow (x i : Nat) : bitAt x i = bitPow x (2 ^ i) := by
  unfold bitAt bitPow
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

lemma foldl_xor_filter (cols : List Nat) (p q : Nat → Bool) (init : Bool) :
    cols.foldl (fun acc x => xor acc (p x && q x)) init =
      (cols.filter p).foldl (fun acc x => xor acc (q x)) init := by
  induction cols generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p x <;> simp [ih]

lemma symTensorAt_aab_eq_filter (cols : List Nat) (a b : Nat) :
    symTensorAt cols a a b =
      (cols.filter (fun x => bitPow x (2 ^ a))).foldl (fun acc x => xor acc (bitPow x (2 ^ b))) false := by
  unfold symTensorAt
  have hfn : (fun acc x => xor acc (bitAt x a && bitAt x a && bitAt x b)) =
      (fun acc x => xor acc (bitPow x (2 ^ a) && bitPow x (2 ^ b))) := by
    funext acc x; simp only [bitAt_eq_bitPow, Bool.and_self]
  rw [hfn, foldl_xor_filter]

lemma symTensorAt_apq_eq_filter (cols : List Nat) (a p q : Nat) :
    symTensorAt cols a p q =
      (cols.filter (fun x => bitPow x (2 ^ p) && bitPow x (2 ^ q))).foldl
        (fun acc x => xor acc (bitPow x (2 ^ a))) false := by
  unfold symTensorAt
  have hfn : (fun acc x => xor acc (bitAt x a && bitAt x p && bitAt x q)) =
      (fun acc x => xor acc ((bitPow x (2 ^ p) && bitPow x (2 ^ q)) && bitPow x (2 ^ a))) := by
    funext acc x; simp only [bitAt_eq_bitPow]
    cases bitPow x (2 ^ a) <;> cases bitPow x (2 ^ p) <;> cases bitPow x (2 ^ q) <;> rfl
  rw [hfn, foldl_xor_filter]

def checkInvHeader (m rho : Nat) (pairs : List (Nat × Nat)) (gRows : List (List Nat)) : Bool :=
  (pairs.length == rho) &&
  (gRows.length == rho) &&
  (pairs.all fun pq => pq.1 < m && pq.2 < m) &&
  (gRows.all fun row => row.all fun a => a < m)

def checkInvFast (m : Nat) (cols : List Nat) (pow2 : Array Nat)
    (pairs : List (Nat × Nat)) (gRows : List (List Nat)) : Bool :=
  let vecs : Array (Array Bool) := (pairs.map fun pq =>
    let pp := pow2.getD pq.1 0
    let qq := pow2.getD pq.2 0
    let flt := cols.filter (fun x => bitPow x pp && bitPow x qq)
    Array.ofFn (n := m) fun a =>
      let pa := pow2.getD a.val 0
      flt.foldl (fun acc x => xor acc (bitPow x pa)) false).toArray
  (List.range gRows.length).all fun l =>
    let row := gRows.getD l []
    (List.range pairs.length).all fun k =>
      let vk := vecs.getD k #[]
      let val := row.foldl (fun acc a => xor acc (vk.getD a false)) false
      val == (k == l)

def dotBoolPow (rQ : Nat) (pow2 : Array Nat) (uMask vMask : Nat) : Bool :=
  (List.range rQ).foldl (fun acc j =>
    let pj := pow2.getD j 0
    xor acc (bitPow uMask pj && bitPow vMask pj)) false

def checkQFast (cols : List Nat) (pow2 : Array Nat) (uMasks vMasks : Array Nat)
    (m rQ : Nat) : Bool :=
  (List.range m).all fun a =>
    let pa := pow2.getD a 0
    let flt := cols.filter (fun x => bitPow x pa)
    let um := uMasks.getD a 0
    (List.range m).all fun b =>
      let pb := pow2.getD b 0
      let lhs := flt.foldl (fun acc x => xor acc (bitPow x pb)) false
      let rhs := dotBoolPow rQ pow2 um (vMasks.getD b 0)
      lhs == rhs

def rowVec (m : Nat) (row : List Nat) : Fin m → ZMod 2 :=
  row.foldl (fun v idx => fun a => v a + if idx = a.val then 1 else 0) 0

lemma sum_rowVec_mul_aux (m : Nat) (row : List Nat) (init : Fin m → ZMod 2)
    (hrow : ∀ idx ∈ row, idx < m) (f : Fin m → ZMod 2) :
    ∑ a : Fin m, (row.foldl (fun v idx => fun a => v a + if idx = a.val then 1 else 0) init) a * f a =
      (∑ a : Fin m, init a * f a) +
        row.foldl (fun acc idx => acc + if h : idx < m then f ⟨idx, h⟩ else 0) 0 := by
  induction row generalizing init with
  | nil => simp
  | cons idx rest ih =>
    simp only [List.foldl_cons]
    have hidx : idx < m := hrow idx (by simp)
    have hrest : ∀ j ∈ rest, j < m := fun j hj => hrow j (by simp [hj])
    rw [ih _ hrest]
    have hstep : ∑ a : Fin m, (init a + if idx = a.val then 1 else 0) * f a =
        (∑ a : Fin m, init a * f a) + f ⟨idx, hidx⟩ := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨idx, hidx⟩]
      · simp
      · intro a _ ha; have hne : idx ≠ a.val := fun h => ha (Fin.ext h.symm); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfold : ∀ (l : List Nat) (c : ZMod 2),
        l.foldl (fun acc i => acc + if h : i < m then f ⟨i, h⟩ else 0) c =
          c + l.foldl (fun acc i => acc + if h : i < m then f ⟨i, h⟩ else 0) 0 := by
      intro l
      induction l with
      | nil => intro c; simp
      | cons y ys ihy =>
        intro c; simp only [List.foldl_cons]; rw [ihy (c + _), ihy (0 + _)]; ring
    rw [hstep, hfold rest (0 + if h : idx < m then f ⟨idx, h⟩ else 0)]
    simp only [hidx, dite_true, zero_add]; ring

lemma sum_rowVec_mul_bool (m : Nat) (row : List Nat) (hrow : ∀ idx ∈ row, idx < m)
    (g : Nat → Bool) :
    ∑ a : Fin m, rowVec m row a * boolToZ2 (g a.val) =
      boolToZ2 (row.foldl (fun acc idx => xor acc (g idx)) false) := by
  unfold rowVec
  rw [sum_rowVec_mul_aux m row 0 hrow (fun a => boolToZ2 (g a.val))]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have haux : ∀ (l : List Nat) (hl : ∀ idx ∈ l, idx < m) (b : Bool),
      l.foldl (fun acc idx => acc + if h : idx < m then boolToZ2 (g (⟨idx, h⟩ : Fin m).val) else 0)
        (boolToZ2 b) = boolToZ2 (l.foldl (fun acc idx => xor acc (g idx)) b) := by
    intro l
    induction l with
    | nil => intro _ b; rfl
    | cons y ys ih =>
      intro hl b
      have hy : y < m := hl y (by simp)
      have hys : ∀ j ∈ ys, j < m := fun j hj => hl j (by simp [hj])
      simp only [List.foldl_cons, hy, dite_true]
      rw [← boolToZ2_xor b (g y)]
      exact ih hys (xor b (g y))
  exact haux row hrow false

lemma boolToZ2_dotBoolPow (rQ : Nat) (pow2 : Array Nat) (hpow : ∀ j < rQ, pow2.getD j 0 = 2 ^ j)
    (uMask vMask : Nat) :
    boolToZ2 (dotBoolPow rQ pow2 uMask vMask) =
      ∑ j : Fin rQ, boolToZ2 (bitPow uMask (2 ^ j.val)) * boolToZ2 (bitPow vMask (2 ^ j.val)) := by
  unfold dotBoolPow
  rw [boolToZ2_foldl_xor, boolToZ2_false, zero_add]
  have hlen : (List.range rQ).length = rQ := List.length_range
  refine Finset.sum_bij (fun (t : Fin (List.range rQ).length) _ => ⟨t.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun t1 _ t2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun t _ => ?_)
  have ht : t.val < rQ := by omega
  have hget : (List.range rQ)[t] = t.val := List.getElem_range t.isLt
  rw [hget, hpow t.val ht, boolToZ2_and]

theorem general_isotropy_of_fast
    (m rho rQ : Nat) (hrQ : rQ ≤ m)
    (target cols : List Nat)
    (pow2 uMasks vMasks : Array Nat)
    (pairs : List (Nat × Nat))
    (gRows : List (List Nat))
    (h_sig : HasSameSignature m target cols)
    (h_pow : ∀ i < m, pow2.getD i 0 = 2 ^ i)
    (h_hdr : checkInvHeader m rho pairs gRows = true)
    (h_inv : checkInvFast m target pow2 pairs gRows = true)
    (h_q : checkQFast target pow2 uMasks vMasks m rQ = true) :
    2 * rho - rQ ≤ cols.length := by
  unfold checkInvHeader at h_hdr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h_hdr
  obtain ⟨⟨⟨hplen, hglen⟩, hp_lt⟩, hg_lt⟩ := h_hdr
  have hp_mem : ∀ k : Fin rho, (pairs.getD k.val (0, 0)).1 < m ∧ (pairs.getD k.val (0, 0)).2 < m := by
    intro k
    have hk : k.val < pairs.length := by omega
    have hget : pairs.getD k.val (0, 0) = pairs[k.val] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]; exact hp_lt pairs[k.val] (List.getElem_mem hk)
  let p : Fin rho → Fin m := fun k => ⟨(pairs.getD k.val (0, 0)).1, (hp_mem k).1⟩
  let q : Fin rho → Fin m := fun k => ⟨(pairs.getD k.val (0, 0)).2, (hp_mem k).2⟩
  let G : Fin rho → Fin m → ZMod 2 := fun l => rowVec m (gRows.getD l.val [])
  let U : Matrix (Fin m) (Fin rQ) (ZMod 2) :=
    Matrix.of fun a j => boolToZ2 (bitPow (uMasks.getD a.val 0) (2 ^ j.val))
  let V : Matrix (Fin rQ) (Fin m) (ZMod 2) :=
    Matrix.of fun j b => boolToZ2 (bitPow (vMasks.getD b.val 0) (2 ^ j.val))
  refine general_isotropy_floor m rho rQ target cols h_sig p q G ?_ U V ?_
  · intro k l
    have hl_len : l.val < gRows.length := by omega
    have hk_len : k.val < pairs.length := by omega
    have hrow_lt : ∀ idx ∈ gRows.getD l.val [], idx < m := by
      have hget : gRows.getD l.val [] = gRows[l.val] := by simp [List.getD_eq_getElem?_getD, hl_len]
      rw [hget]; exact hg_lt gRows[l.val] (List.getElem_mem hl_len)
    rw [sum_rowVec_mul_bool m (gRows.getD l.val []) hrow_lt
      (fun a => symTensorAt target a (p k).val (q k).val)]
    unfold checkInvFast at h_inv
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h_inv
    have hkl := h_inv l.val hl_len k.val hk_len
    have hp1 : pow2.getD (pairs[k.val]).1 0 = 2 ^ (pairs[k.val]).1 :=
      h_pow (pairs[k.val]).1 (hp_lt pairs[k.val] (List.getElem_mem hk_len)).1
    have hp2 : pow2.getD (pairs[k.val]).2 0 = 2 ^ (pairs[k.val]).2 :=
      h_pow (pairs[k.val]).2 (hp_lt pairs[k.val] (List.getElem_mem hk_len)).2
    have hgetp : (p k).val = (pairs[k.val]).1 := by simp [p, List.getD_eq_getElem?_getD, hk_len]
    have hgetq : (q k).val = (pairs[k.val]).2 := by simp [q, List.getD_eq_getElem?_getD, hk_len]
    have hvk_elem : ∀ a < m,
        ((pairs.map fun pq =>
            Array.ofFn (n := m) fun a : Fin m =>
              (target.filter (fun x => bitPow x (pow2.getD pq.1 0) && bitPow x (pow2.getD pq.2 0))).foldl
                (fun acc x => xor acc (bitPow x (pow2.getD a.val 0))) false).toArray.getD k.val #[]).getD a false =
        symTensorAt target a (p k).val (q k).val := by
      intro a ha
      rw [hgetp, hgetq, symTensorAt_apq_eq_filter]
      have hpa := h_pow a ha
      simp at hp1 hp2 hpa
      simp [hk_len, ha, hp1, hp2, hpa]
    have hfold_eq : ∀ (xs : List Nat) (hxs : ∀ a ∈ xs, a < m) (init : Bool),
        xs.foldl (fun acc a => xor acc
          (((pairs.map fun pq =>
            Array.ofFn (n := m) fun a : Fin m =>
              (target.filter (fun x => bitPow x (pow2.getD pq.1 0) && bitPow x (pow2.getD pq.2 0))).foldl
                (fun acc x => xor acc (bitPow x (pow2.getD a.val 0))) false).toArray.getD k.val #[]).getD a false)) init =
        xs.foldl (fun acc a => xor acc (symTensorAt target a (p k).val (q k).val)) init := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons y ys ih =>
        intro hxs init
        have hy : y < m := hxs y (by simp)
        have hys : ∀ j ∈ ys, j < m := fun j hj => hxs j (by simp [hj])
        simp only [List.foldl_cons, hvk_elem y hy]
        exact ih hys _
    rw [hfold_eq (gRows.getD l.val []) hrow_lt false] at hkl
    rw [hkl]
    by_cases heq : k = l
    · subst heq; simp [boolToZ2_true]
    · have hne : (k.val == l.val) = false := beq_eq_false_iff_ne.mpr (fun h => heq (Fin.ext h))
      simp [heq, hne, boolToZ2_false]
  · intro a b
    unfold checkQFast at h_q
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h_q
    have hab := h_q a.val a.isLt b.val b.isLt
    simp only [h_pow a.val a.isLt, h_pow b.val b.isLt] at hab
    rw [← symTensorAt_aab_eq_filter] at hab
    rw [hab]
    exact boolToZ2_dotBoolPow rQ pow2 (fun j hj => h_pow j (by omega))
      (uMasks.getD a.val 0) (vMasks.getD b.val 0)

end PdcDualRecords
