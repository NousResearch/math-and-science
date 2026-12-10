import Lemmas.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section IsotropyFloor

open Matrix

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma boolToZ2_false : boolToZ2 false = 0 := rfl
lemma boolToZ2_true : boolToZ2 true = 1 := rfl

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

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

theorem pure_cubic_isotropy_floor
    (m ρ : Nat) (hρ : 0 < ρ)
    (target cols : List Nat)
    (h_sig : HasSameSignature m target cols)
    (h_pure : ∀ a b : Fin m, symTensorAt target a.val a.val b.val = false)
    (p q : Fin ρ → Fin m)
    (G : Fin ρ → Fin m → ZMod 2)
    (h_inv : ∀ k l : Fin ρ,
      ∑ a : Fin m, G l a * boolToZ2 (symTensorAt target a.val (p k).val (q k).val) =
        if k = l then 1 else 0) :
    2 * ρ + 1 ≤ cols.length := by
  let r := cols.length
  let A : Matrix (Fin r) (Fin m) (ZMod 2) :=
    Matrix.of fun t a => boolToZ2 (bitAt cols[t] a.val)
  have hS : ∀ u v w : Fin m,
      ∑ t : Fin r, A t u * A t v * A t w = boolToZ2 (symTensorAt target u.val v.val w.val) := by
    intro u v w
    rw [← h_sig u v w, boolToZ2_symTensorAt]
    rfl
  have h_dot : ∀ a b : Fin m, ∑ t : Fin r, A t a * A t b = 0 := by
    intro a b
    have h1 : ∑ t : Fin r, A t a * A t b = ∑ t : Fin r, A t a * A t a * A t b := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zmod2_mul_self]
    rw [h1, hS a a b, h_pure a b, boolToZ2_false]
  let L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := A.mulVecLin
  let L_adj : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := Aᵀ.mulVecLin
  have h_iso : LinearMap.range L ≤ LinearMap.ker L_adj := by
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    ext a
    simp only [L, L_adj, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ∑ t : Fin r, A t a * (A t b * w b) = w b * ∑ t : Fin r, A t a * A t b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [this, h_dot a b, mul_zero]
  have h_tr : Module.finrank (ZMod 2) (LinearMap.range L_adj) =
      Module.finrank (ZMod 2) (LinearMap.range L) := by
    simpa [L, L_adj, Matrix.rank] using Matrix.rank_transpose A
  have h_rn_adj : Module.finrank (ZMod 2) (LinearMap.range L_adj) +
      Module.finrank (ZMod 2) (LinearMap.ker L_adj) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker L_adj
    simpa [Module.finrank_pi] using h
  have h_iso_rank : Module.finrank (ZMod 2) (LinearMap.range L) ≤
      Module.finrank (ZMod 2) (LinearMap.ker L_adj) := Submodule.finrank_mono h_iso
  have h_2L_le_r : 2 * Module.finrank (ZMod 2) (LinearMap.range L) ≤ r := by omega
  let M : Matrix (Fin ρ) (Fin m) (ZMod 2) :=
    Matrix.of fun k a => boolToZ2 (symTensorAt target a.val (p k).val (q k).val)
  let F : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin ρ → ZMod 2) := M.mulVecLin
  have hF_eq : ∀ (w : Fin m → ZMod 2) (k : Fin ρ),
      F w k = ∑ t : Fin r, A t (p k) * A t (q k) * L w t := by
    intro w k
    simp only [F, L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    calc ∑ a : Fin m, boolToZ2 (symTensorAt target a.val (p k).val (q k).val) * w a
        = ∑ a : Fin m, (∑ t : Fin r, A t a * A t (p k) * A t (q k)) * w a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hS a (p k) (q k)]
      _ = ∑ a : Fin m, ∑ t : Fin r, (A t a * A t (p k) * A t (q k)) * w a := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
      _ = ∑ t : Fin r, ∑ a : Fin m, (A t a * A t (p k) * A t (q k)) * w a := Finset.sum_comm
      _ = ∑ t : Fin r, A t (p k) * A t (q k) * ∑ a : Fin m, A t a * w a := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
  have h_ker_le : LinearMap.ker L ≤ LinearMap.ker F := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    ext k
    rw [hF_eq w k, hw]
    simp
  let Gmat : Matrix (Fin m) (Fin ρ) (ZMod 2) := Matrix.of fun a l => G l a
  have hF_surj : Function.Surjective F := by
    intro y
    refine ⟨Gmat.mulVecLin y, ?_⟩
    ext k
    simp only [F, M, Gmat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ l : Fin ρ, ∑ a : Fin m, boolToZ2 (symTensorAt target a.val (p k).val (q k).val) * (G l a * y l)
        = ∑ l : Fin ρ, y l * ∑ a : Fin m, G l a * boolToZ2 (symTensorAt target a.val (p k).val (q k).val) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
      _ = ∑ l : Fin ρ, y l * (if k = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [h_inv k l]
      _ = y k := by simp
  have h_range_F : Module.finrank (ZMod 2) (LinearMap.range F) = ρ := by
    rw [LinearMap.range_eq_top.mpr hF_surj, finrank_top, Module.finrank_pi]
    simp
  have h_rn_L : Module.finrank (ZMod 2) (LinearMap.range L) +
      Module.finrank (ZMod 2) (LinearMap.ker L) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    simpa [Module.finrank_pi] using h
  have h_rn_F : Module.finrank (ZMod 2) (LinearMap.range F) +
      Module.finrank (ZMod 2) (LinearMap.ker F) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker F
    simpa [Module.finrank_pi] using h
  have h_ker_rank : Module.finrank (ZMod 2) (LinearMap.ker L) ≤
      Module.finrank (ZMod 2) (LinearMap.ker F) := Submodule.finrank_mono h_ker_le
  have h_rho_le_L : ρ ≤ Module.finrank (ZMod 2) (LinearMap.range L) := by omega
  by_contra hlt
  have hr : r = 2 * ρ := by omega
  have h_L_eq_rho : Module.finrank (ZMod 2) (LinearMap.range L) = ρ := by omega
  have h_range_eq_kerAdj : LinearMap.range L = LinearMap.ker L_adj :=
    Submodule.eq_of_le_of_finrank_eq h_iso (by omega)
  let ones : Fin r → ZMod 2 := fun _ => 1
  have h_ones_mem : ones ∈ LinearMap.ker L_adj := by
    rw [LinearMap.mem_ker]
    ext a
    simp only [L_adj, ones, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply, mul_one]
    have h1 : ∑ t : Fin r, A t a = ∑ t : Fin r, A t a * A t a * A t a := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zmod2_mul_self, zmod2_mul_self]
    rw [h1, hS a a a, h_pure a a, boolToZ2_false]
  rw [← h_range_eq_kerAdj] at h_ones_mem
  rcases h_ones_mem with ⟨w, hw⟩
  have hw_kerF : w ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    ext k
    rw [hF_eq w k, hw]
    simp only [ones, mul_one, Pi.zero_apply]
    exact h_dot (p k) (q k)
  have h_ker_eq : LinearMap.ker L = LinearMap.ker F :=
    Submodule.eq_of_le_of_finrank_eq h_ker_le (by omega)
  rw [← h_ker_eq, LinearMap.mem_ker] at hw_kerF
  have h_ones_zero : ones = 0 := by rw [← hw, hw_kerF]
  have h01 : (1 : ZMod 2) = 0 := congrFun h_ones_zero ⟨0, by omega⟩
  exact one_ne_zero h01

def bitPow (x pow2 : Nat) : Bool := (x / pow2) % 2 == 1

def powList (m : Nat) : List Nat := (List.range m).map (fun i => 2 ^ i)

def checkPureBand (m lo hi : Nat) (cols : List Nat) : Bool :=
  let pows := powList m
  ((List.range (hi - lo)).map (fun d => 2 ^ (lo + d))).all fun pa =>
    let flt := cols.filter (fun x => bitPow x pa)
    pows.all fun pb =>
      !(flt.foldl (fun acc x => xor acc (bitPow x pb)) false)

def checkInvHeader (m rho : Nat) (pairs : List (Nat × Nat)) (gRows : List (List Nat)) : Bool :=
  (pairs.length == rho) &&
  (gRows.length == rho) &&
  (pairs.all fun pq => pq.1 < m && pq.2 < m) &&
  (gRows.all fun row => row.all fun a => a < m)

def checkInvBand (cols : List Nat) (pairs : List (Nat × Nat))
    (gRows : List (List Nat)) (lo hi : Nat) : Bool :=
  let flts := pairs.map fun pq =>
    let pp := 2 ^ pq.1
    let qq := 2 ^ pq.2
    cols.filter (fun x => bitPow x pp && bitPow x qq)
  (List.range (hi - lo)).all fun dl =>
    let l := lo + dl
    let rowPows := (gRows.getD l []).map (fun a => 2 ^ a)
    (List.range pairs.length).all fun k =>
      let flt := flts.getD k []
      let val := rowPows.foldl (fun acc pa =>
        flt.foldl (fun acc2 x => xor acc2 (bitPow x pa)) acc) false
      val == (k == l)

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

lemma foldl_xor_init (l : List Nat) (f : Nat → Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init =
      xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (xor init (f x)), ih (xor false (f x))]
    simp

lemma symTensorAt_aab_eq_filter (cols : List Nat) (a b : Nat) :
    symTensorAt cols a a b =
      (cols.filter (fun x => bitPow x (2 ^ a))).foldl (fun acc x => xor acc (bitPow x (2 ^ b))) false := by
  unfold symTensorAt
  have hfn : (fun acc x => xor acc (bitAt x a && bitAt x a && bitAt x b)) =
      (fun acc x => xor acc (bitPow x (2 ^ a) && bitPow x (2 ^ b))) := by
    funext acc x
    simp only [bitAt_eq_bitPow, Bool.and_self]
  rw [hfn, foldl_xor_filter]

lemma symTensorAt_apq_eq_filter (cols : List Nat) (a p q : Nat) :
    symTensorAt cols a p q =
      (cols.filter (fun x => bitPow x (2 ^ p) && bitPow x (2 ^ q))).foldl
        (fun acc x => xor acc (bitPow x (2 ^ a))) false := by
  unfold symTensorAt
  have hfn : (fun acc x => xor acc (bitAt x a && bitAt x p && bitAt x q)) =
      (fun acc x => xor acc ((bitPow x (2 ^ p) && bitPow x (2 ^ q)) && bitPow x (2 ^ a))) := by
    funext acc x
    simp only [bitAt_eq_bitPow]
    cases bitPow x (2 ^ a) <;> cases bitPow x (2 ^ p) <;> cases bitPow x (2 ^ q) <;> rfl
  rw [hfn, foldl_xor_filter]

lemma pure_band_of_checkPureBand (m lo hi : Nat) (cols : List Nat)
    (h : checkPureBand m lo hi cols = true) :
    ∀ a b : Fin m, lo ≤ a.val → a.val < hi → symTensorAt cols a.val a.val b.val = false := by
  intro a b hlo hhi
  unfold checkPureBand powList at h
  simp only [List.all_eq_true, List.mem_map, List.mem_range, Bool.not_eq_true'] at h
  have hd : a.val - lo < hi - lo := by omega
  have ha : lo + (a.val - lo) = a.val := by omega
  have h1 := h (2 ^ a.val) ⟨a.val - lo, hd, by rw [ha]⟩ (2 ^ b.val) ⟨b.val, b.isLt, rfl⟩
  rw [symTensorAt_aab_eq_filter]
  exact h1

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
      · intro a _ ha
        have hne : idx ≠ a.val := fun h => ha (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfold : ∀ (l : List Nat) (c : ZMod 2),
        l.foldl (fun acc i => acc + if h : i < m then f ⟨i, h⟩ else 0) c =
          c + l.foldl (fun acc i => acc + if h : i < m then f ⟨i, h⟩ else 0) 0 := by
      intro l
      induction l with
      | nil => intro c; simp
      | cons y ys ihy =>
        intro c
        simp only [List.foldl_cons]
        rw [ihy (c + _), ihy (0 + _)]
        ring
    rw [hstep, hfold rest (0 + if h : idx < m then f ⟨idx, h⟩ else 0)]
    simp only [hidx, dite_true, zero_add]
    ring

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

theorem pure_cubic_lower_bound_of_bands
    (m rho : Nat) (hrho : 0 < rho)
    (target cols : List Nat)
    (pairs : List (Nat × Nat))
    (gRows : List (List Nat))
    (h_sig : HasSameSignature m target cols)
    (h_pure : ∀ a b : Fin m, symTensorAt target a.val a.val b.val = false)
    (h_hdr : checkInvHeader m rho pairs gRows = true)
    (h_bands : ∀ l : Fin rho, ∃ lo hi, lo ≤ l.val ∧ l.val < hi ∧
      checkInvBand target pairs gRows lo hi = true) :
    2 * rho + 1 ≤ cols.length := by
  unfold checkInvHeader at h_hdr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h_hdr
  obtain ⟨⟨⟨hplen, hglen⟩, hp_lt⟩, hg_lt⟩ := h_hdr
  have hp_mem : ∀ k : Fin rho, (pairs.getD k.val (0, 0)).1 < m ∧ (pairs.getD k.val (0, 0)).2 < m := by
    intro k
    have hk : k.val < pairs.length := by omega
    have hget : pairs.getD k.val (0, 0) = pairs[k.val] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    exact hp_lt pairs[k.val] (List.getElem_mem hk)
  let p : Fin rho → Fin m := fun k => ⟨(pairs.getD k.val (0, 0)).1, (hp_mem k).1⟩
  let q : Fin rho → Fin m := fun k => ⟨(pairs.getD k.val (0, 0)).2, (hp_mem k).2⟩
  let G : Fin rho → Fin m → ZMod 2 := fun l => rowVec m (gRows.getD l.val [])
  refine pure_cubic_isotropy_floor m rho hrho target cols h_sig h_pure p q G ?_
  intro k l
  have hl_len : l.val < gRows.length := by omega
  have hk_len : k.val < pairs.length := by omega
  have hrow_lt : ∀ idx ∈ gRows.getD l.val [], idx < m := by
    have hget : gRows.getD l.val [] = gRows[l.val] := by simp [List.getD_eq_getElem?_getD, hl_len]
    rw [hget]
    exact hg_lt gRows[l.val] (List.getElem_mem hl_len)
  rw [sum_rowVec_mul_bool m (gRows.getD l.val []) hrow_lt
    (fun a => symTensorAt target a (p k).val (q k).val)]
  obtain ⟨lo, hi, hlo, hhi, hband⟩ := h_bands l
  unfold checkInvBand at hband
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hband
  have hdl : l.val - lo < hi - lo := by omega
  have hl_eq : lo + (l.val - lo) = l.val := by omega
  have hkl := hband (l.val - lo) hdl k.val hk_len
  simp only [hl_eq] at hkl
  have hflt : (pairs.map fun pq =>
      target.filter (fun x => bitPow x (2 ^ pq.1) && bitPow x (2 ^ pq.2))).getD k.val [] =
      target.filter (fun x => bitPow x (2 ^ (p k).val) && bitPow x (2 ^ (q k).val)) := by
    simp [List.getD_eq_getElem?_getD, hk_len, p, q]
  rw [hflt] at hkl
  have hfold_eq :
      ((gRows.getD l.val []).map (fun a => 2 ^ a)).foldl
        (fun acc pa =>
          (target.filter (fun x => bitPow x (2 ^ (p k).val) && bitPow x (2 ^ (q k).val))).foldl
            (fun acc2 x => xor acc2 (bitPow x pa)) acc) false =
      (gRows.getD l.val []).foldl
        (fun acc a => xor acc (symTensorAt target a (p k).val (q k).val)) false := by
    rw [List.foldl_map]
    congr 1
    funext acc a
    rw [foldl_xor_init, symTensorAt_apq_eq_filter]
  rw [hfold_eq] at hkl
  rw [hkl]
  by_cases heq : k = l
  · subst heq; simp [boolToZ2_true]
  · have hne : (k.val == l.val) = false := beq_eq_false_iff_ne.mpr (fun h => heq (Fin.ext h))
    simp [heq, hne, boolToZ2_false]

theorem pure_cubic_lower_bound_single
    (m rho : Nat) (hrho : 0 < rho)
    (target cols : List Nat)
    (pairs : List (Nat × Nat))
    (gRows : List (List Nat))
    (h_sig : HasSameSignature m target cols)
    (h_pure : checkPureBand m 0 m target = true)
    (h_hdr : checkInvHeader m rho pairs gRows = true)
    (h_inv : checkInvBand target pairs gRows 0 rho = true) :
    2 * rho + 1 ≤ cols.length :=
  pure_cubic_lower_bound_of_bands m rho hrho target cols pairs gRows h_sig
    (fun a b => pure_band_of_checkPureBand m 0 m target h_pure a b (Nat.zero_le _) a.isLt)
    h_hdr
    (fun l => ⟨0, rho, Nat.zero_le _, l.isLt, h_inv⟩)

end IsotropyFloor
