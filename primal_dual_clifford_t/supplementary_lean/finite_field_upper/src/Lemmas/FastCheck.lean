import Lemmas.Defs

namespace PdcPrimalGFExt

lemma bitAt_eq_div_mod (x i : Nat) : bitAt x i = ((x / 2 ^ i) % 2 == 1) := by
  unfold bitAt
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

def bitPow (x p2 : Nat) : Bool := (x / p2) % 2 == 1

lemma bitPow_eq_bitAt (x i : Nat) : bitPow x (2 ^ i) = bitAt x i := by
  simp [bitPow, bitAt_eq_div_mod]

lemma symTensorAt_comm12 (cols : List Nat) (u v w : Nat) :
    symTensorAt cols u v w = symTensorAt cols v u w := by
  unfold symTensorAt
  have h : ∀ init, cols.foldl (fun acc x => xor acc (bitAt x u && bitAt x v && bitAt x w)) init =
                   cols.foldl (fun acc x => xor acc (bitAt x v && bitAt x u && bitAt x w)) init := by
    induction cols with
    | nil => intro init; rfl
    | cons c cs ih =>
      intro init
      have hc : (bitAt c u && bitAt c v && bitAt c w) = (bitAt c v && bitAt c u && bitAt c w) := by
        cases bitAt c u <;> cases bitAt c v <;> cases bitAt c w <;> rfl
      rw [List.foldl_cons, List.foldl_cons, hc]
      exact ih _
  exact h false

private lemma foldl_xor_shift (cols : List Nat) (u v w : Nat) (init : Bool) :
    cols.foldl (fun acc x => xor acc (bitAt x u && bitAt x v && bitAt x w)) init =
    xor init (cols.foldl (fun acc x => xor acc (bitAt x u && bitAt x v && bitAt x w)) false) := by
  induction cols generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih, ih (bitAt c u && bitAt c v && bitAt c w), Bool.xor_assoc]

lemma symTensorAt_append (a b : List Nat) (u v w : Nat) :
    symTensorAt (a ++ b) u v w = xor (symTensorAt a u v w) (symTensorAt b u v w) := by
  unfold symTensorAt
  rw [List.foldl_append, foldl_xor_shift]

lemma symTensorAt_eq_of_append_false {a b : List Nat} {u v w : Nat}
    (h : symTensorAt (a ++ b) u v w = false) :
    symTensorAt a u v w = symTensorAt b u v w := by
  rw [symTensorAt_append] at h
  cases ha : symTensorAt a u v w <;> cases hb : symTensorAt b u v w <;> simp_all

private lemma symTensorAt_eq_filter_mod2 (cols : List Nat) (u v w : Nat) :
    symTensorAt cols u v w =
      ((((cols.filter (fun x => bitAt x u)).filter (fun x => bitAt x v)).filter (fun x => bitAt x w)).length % 2 == 1) := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    unfold symTensorAt
    rw [List.foldl_cons, foldl_xor_shift]
    simp only [Bool.false_xor]
    change xor (bitAt c u && bitAt c v && bitAt c w) (symTensorAt cs u v w) = _
    rw [ih]
    cases hu : bitAt c u <;> cases hv : bitAt c v <;> cases hw : bitAt c w <;>
      simp only [List.filter_cons, hu, hv, hw, Bool.and_false, Bool.and_true, Bool.false_xor,
        List.length_cons, ite_true, ite_false, Bool.false_eq_true]
    set k := ((cs.filter (fun x => bitAt x u)).filter (fun x => bitAt x v)).filter (fun x => bitAt x w) |>.length
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]

def pack512 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => pack512 k x + (if bitPow x (2 ^ k) then 512 ^ k else 0)

def pack512FastAux (x : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, p2, p512 =>
    (if bitPow x p2 then p512 else 0) + pack512FastAux x k (2 * p2) (512 * p512)

private lemma pack512_eq_sum_digits (m x : Nat) :
    pack512 m x = pack512FastAux x m 1 1 := by
  have hgen : ∀ k j : Nat,
      pack512FastAux x k (2 ^ j) (512 ^ j) =
        pack512 (j + k) x - pack512 j x := by
    intro k
    induction k with
    | zero => intro j; simp [pack512FastAux]
    | succ k ih =>
      intro j
      simp only [pack512FastAux]
      have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h512 : 512 * 512 ^ j = 512 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2, h512, ih (j + 1)]
      have hmono : ∀ a b : Nat, a ≤ b → pack512 a x ≤ pack512 b x := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc]
          simp only [pack512]
          omega
      have hle1 : pack512 j x ≤ pack512 (j + 1) x := hmono j (j + 1) (by omega)
      have hle2 : pack512 (j + 1) x ≤ pack512 (j + 1 + k) x := hmono (j + 1) (j + 1 + k) (by omega)
      have hstep : pack512 (j + 1) x = pack512 j x + (if bitPow x (2 ^ j) then 512 ^ j else 0) := rfl
      have hidx : j + (k + 1) = j + 1 + k := by omega
      rw [hidx]
      omega
  have h0 := hgen m 0
  simp only [Nat.pow_zero, Nat.zero_add, pack512, Nat.sub_zero] at h0
  exact h0.symm

def sumPack512 (m : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + pack512 m x) 0

private lemma foldl_add_shift (f : Nat → Nat) (xs : List Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ih (f c), Nat.add_assoc]

private lemma sumPack512_cons (m c : Nat) (cs : List Nat) :
    sumPack512 m (c :: cs) = pack512 m c + sumPack512 m cs := by
  unfold sumPack512
  rw [List.foldl_cons, Nat.zero_add, foldl_add_shift]

private lemma sumPack512_step (m : Nat) (xs : List Nat) :
    sumPack512 (m + 1) xs =
      sumPack512 m xs + (xs.filter (fun x => bitAt x m)).length * 512 ^ m := by
  induction xs with
  | nil => simp [sumPack512]
  | cons c cs ih =>
    rw [sumPack512_cons, sumPack512_cons, ih]
    simp only [pack512, bitPow_eq_bitAt, List.filter_cons]
    cases bitAt c m <;> simp [Nat.add_mul] <;> omega

private lemma pack512_lt (m x : Nat) : 511 * pack512 m x < 512 ^ m := by
  induction m with
  | zero => simp [pack512]
  | succ m ih =>
    simp only [pack512, Nat.pow_succ]
    cases bitPow x (2 ^ m) <;> simp <;> omega

private lemma sumPack512_lt (m : Nat) (xs : List Nat) (hlen : xs.length < 512) :
    sumPack512 m xs < 512 ^ m := by
  have hmul : ∀ ys : List Nat, 511 * sumPack512 m ys ≤ ys.length * (512 ^ m - 1) := by
    intro ys
    induction ys with
    | nil => simp [sumPack512]
    | cons c cs ih =>
      rw [sumPack512_cons, List.length_cons]
      have hc : 511 * pack512 m c ≤ 512 ^ m - 1 := by
        have := pack512_lt m c
        omega
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
  have h1 := hmul xs
  have hpos : 0 < 512 ^ m := Nat.pow_pos (by omega)
  have h2 : xs.length * (512 ^ m - 1) ≤ 511 * (512 ^ m - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 511 * sumPack512 m xs ≤ 511 * (512 ^ m - 1) := Nat.le_trans h1 h2
  have h4 : sumPack512 m xs ≤ 512 ^ m - 1 := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

lemma sumPack512_digit (m : Nat) (xs : List Nat) (hlen : xs.length < 512) (w : Nat) (hw : w < m) :
    (sumPack512 m xs / 512 ^ w) % 512 = (xs.filter (fun x => bitAt x w)).length := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sumPack512_step]
    by_cases hwm : w = m
    · subst hwm
      have hlt := sumPack512_lt w xs hlen
      have hpos : 0 < 512 ^ w := Nat.pow_pos (by omega)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hfl : (xs.filter (fun x => bitAt x w)).length < 512 :=
        Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
      exact Nat.mod_eq_of_lt hfl
    · have hwlt : w < m := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show w + 1 ≤ m by omega)
      have hpow : 512 ^ m = 512 ^ w * (512 * 512 ^ d) := by
        rw [hd, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        rw [Nat.mul_assoc]
      have hpos : 0 < 512 ^ w := Nat.pow_pos (by omega)
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ (512 ^ w), Nat.mul_assoc]
      rw [Nat.add_mul_div_left _ _ hpos]
      have hmul512 : (xs.filter (fun x => bitAt x m)).length * (512 * 512 ^ d) =
          512 * ((xs.filter (fun x => bitAt x m)).length * 512 ^ d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ 512, Nat.mul_assoc]
      rw [hmul512, Nat.add_mul_mod_self_left]
      exact ih hwlt

def allDigitsEven : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, s => (s % 2 == 0) && allDigitsEven k (s / 512)

lemma allDigitsEven_sound {k s : Nat} (h : allDigitsEven k s = true) (w : Nat) (hw : w < k) :
    (s / 512 ^ w) % 2 = 0 := by
  induction k generalizing s w with
  | zero => omega
  | succ k ih =>
    simp only [allDigitsEven, Bool.and_eq_true, beq_iff_eq] at h
    cases w with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      exact h.1
    | succ w =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih h.2 w (by omega)

def checkBand512 (pairs : List (Nat × Nat)) (pow2 : Array Nat) (m u0 count : Nat) : Bool :=
  (List.range count).all fun du =>
    let u := u0 + du
    let p2u := pow2.getD u 0
    let pairsU := pairs.filter (fun xp => bitPow xp.1 p2u)
    (List.range (m - u)).all fun dv =>
      let v := u + dv
      let p2v := pow2.getD v 0
      let s := pairsU.foldl (fun acc xp => if bitPow xp.1 p2v then acc + xp.2 else acc) 0
      allDigitsEven m s

private lemma foldl_filter_pack_eq (m : Nat) (cols : List Nat) (u v : Nat) :
    ((cols.map fun x => (x, pack512 m x)).filter (fun xp => bitPow xp.1 (2 ^ u))).foldl
      (fun acc xp => if bitPow xp.1 (2 ^ v) then acc + xp.2 else acc) 0 =
    sumPack512 m ((cols.filter (fun x => bitAt x u)).filter (fun x => bitAt x v)) := by
  have hgen : ∀ (xs : List Nat) (init : Nat),
      ((xs.map fun x => (x, pack512 m x)).filter (fun xp => bitPow xp.1 (2 ^ u))).foldl
        (fun acc xp => if bitPow xp.1 (2 ^ v) then acc + xp.2 else acc) init =
      ((xs.filter (fun x => bitAt x u)).filter (fun x => bitAt x v)).foldl
        (fun acc x => acc + pack512 m x) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons c cs ih =>
      intro init
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hu_eq : bitPow (c, pack512 m c).1 (2 ^ u) = bitAt c u := bitPow_eq_bitAt c u
      rw [hu_eq]
      cases hu : bitAt c u
      · simp only [Bool.false_eq_true, ite_false]
        exact ih init
      · simp only [ite_true, List.filter_cons, List.foldl_cons]
        have hv_eq : bitPow (c, pack512 m c).1 (2 ^ v) = bitAt c v := bitPow_eq_bitAt c v
        rw [hv_eq]
        cases hv : bitAt c v
        · simp only [Bool.false_eq_true, ite_false]
          exact ih init
        · simp only [ite_true, List.foldl_cons]
          exact ih (init + pack512 m c)
  exact hgen cols 0

lemma checkBand512_sound
    {m u0 count : Nat} {cols : List Nat} {pairs : List (Nat × Nat)} {pow2 : Array Nat}
    (hpairs : pairs = cols.map (fun x => (x, pack512 m x)))
    (hpow2 : ∀ i : Nat, i < m → pow2.getD i 0 = 2 ^ i)
    (hb : checkBand512 pairs pow2 m u0 count = true)
    {u v : Nat} (hu1 : u0 ≤ u) (hu2 : u < u0 + count) (huv : u ≤ v) (hv : v < m) :
    allDigitsEven m (sumPack512 m ((cols.filter (fun x => bitAt x u)).filter (fun x => bitAt x v))) = true := by
  unfold checkBand512 at hb
  simp only [List.all_eq_true, List.mem_range] at hb
  have h1 := hb (u - u0) (by omega) (v - u) (by omega)
  have hu' : u0 + (u - u0) = u := by omega
  have hv' : u + (v - u) = v := by omega
  simp only [hu', hv', hpairs, hpow2 u (by omega), hpow2 v hv, foldl_filter_pack_eq] at h1
  exact h1

lemma hasSameSignature_of_base512
    {m : Nat} {target opt : List Nat}
    (hlen : (opt ++ target).length < 512)
    (hcheck : ∀ u v : Nat, u < m → u ≤ v → v < m →
      allDigitsEven m (sumPack512 m (((opt ++ target).filter (fun x => bitAt x u)).filter (fun x => bitAt x v))) = true) :
    HasSameSignature m target opt := by
  have eq_uv : ∀ u v w : Nat, u < m → u ≤ v → v < m → w < m →
      symTensorAt opt u v w = symTensorAt target u v w := by
    intro u v w hu huv hv hw
    apply symTensorAt_eq_of_append_false
    rw [symTensorAt_eq_filter_mod2]
    set xs := ((opt ++ target).filter (fun x => bitAt x u)).filter (fun x => bitAt x v)
    have hxs_len : xs.length < 512 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)) hlen
    have hev := allDigitsEven_sound (hcheck u v hu huv hv) w hw
    have hdig := sumPack512_digit m xs hxs_len w hw
    have hmod2 : ((sumPack512 m xs / 512 ^ w) % 512) % 2 = (sumPack512 m xs / 512 ^ w) % 2 :=
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 512)
    rw [← hdig, hmod2, hev]
    rfl
  intro u v w
  by_cases huv : u.val ≤ v.val
  · exact eq_uv u.val v.val w.val u.isLt huv v.isLt w.isLt
  · rw [symTensorAt_comm12 opt, symTensorAt_comm12 target]
    exact eq_uv v.val u.val w.val v.isLt (by omega) u.isLt w.isLt

def checkPairsEq (m : Nat) (cols : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs == cols.map (fun x => (x, pack512FastAux x m 1 1))

lemma pairs_eq_of_checkPairsEq {m : Nat} {cols : List Nat} {pairs : List (Nat × Nat)}
    (h : checkPairsEq m cols pairs = true) :
    pairs = cols.map (fun x => (x, pack512 m x)) := by
  unfold checkPairsEq at h
  simp only [beq_iff_eq] at h
  rw [h]
  congr 1
  funext x
  congr 1
  exact (pack512_eq_sum_digits m x).symm

/-- Build packed `(x, pack512 m x)` pairs directly without inlining decimal literals! -/
def mkPairs (m : Nat) (cols : List Nat) : List (Nat × Nat) :=
  cols.map (fun x => (x, pack512FastAux x m 1 1))

lemma mkPairs_eq (m : Nat) (cols : List Nat) :
    mkPairs m cols = cols.map (fun x => (x, pack512 m x)) := by
  unfold mkPairs
  congr 1
  funext x
  congr 1
  exact (pack512_eq_sum_digits m x).symm

end PdcPrimalGFExt
