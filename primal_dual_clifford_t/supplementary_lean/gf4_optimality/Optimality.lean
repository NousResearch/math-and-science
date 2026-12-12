import Lemmas.Defs

namespace PdcParametricGF.GF4Certificate
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
abbrev Point := Fin 63
abbrev Mask := Fin 64
abbrev Triple := Fin 6 × Fin 6 × Fin 6
private def points := List.finRange 63
private def small (n : Nat) : Mask := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
private def entry (t : Triple) (n : Nat) :=
  bitAt n t.1 && bitAt n t.2.1 && bitAt n t.2.2
private def subset (a b : Nat) := (a &&& b) == a
private def unitCol (c : Mask) (p : Point) := c.val == p.val + 1

private def par {α} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, f => f x ^^ par xs f

private def lin {α} (l : List α) (f g : α → Bool) :=
  par l (fun a => f a && g a)

private theorem par_zero {α} (l : List α) : par l (fun _ => false) = false := by
  induction l <;> simp_all [par]

private theorem par_add {α} (l : List α) (f g : α → Bool) :
    par l (fun a => f a ^^ g a) = (par l f ^^ par l g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [par, ih, Bool.xor_assoc]; rw [Bool.xor_left_comm (g a)]

private theorem lin_add {α} (l : List α) (f g h : α → Bool) :
    lin l f (fun a => g a ^^ h a) = (lin l f g ^^ lin l f h) := by
  simp only [lin, Bool.and_xor_distrib_left, par_add]

private theorem lin_zero {α} (l : List α) (f : α → Bool) :
    lin l f (fun _ => false) = false := by simp [lin, par_zero]

private def support (xs : List Nat) (p : Point) := par xs (fun x => unitCol (small x) p)
private def weight (v : Point → Bool) := points.countP v
private def raw (v : Point → Bool) := (points.filter v).map (fun i => i.val + 1)

private theorem frozen_bit (n : Nat) (i : Fin 6) : bitAt (small n).val i = bitAt n i := by
  have rep (x : Nat) : bitAt x i = x.testBit i := by
    unfold bitAt
    rw [Nat.and_one_is_mod]
    change decide ((x >>> i.val) % 2 = 1) = _
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  rw [rep, rep]
  change (n % 2^6).testBit i = _
  rw [Nat.testBit_mod_two_pow]; simp [i.isLt]

private theorem entry_small (n : Nat) (t : Triple) : entry t (small n).val = entry t n := by
  simp [entry, frozen_bit]

private theorem fold_as_par (xs : List Nat) (f : Nat → Bool) (s : Bool) :
    xs.foldl (fun b x => b ^^ f x) s = (s ^^ par xs f) := by
  induction xs generalizing s with
  | nil => simp [par]
  | cons x xs ih => simp [par, ih]

private theorem tensor_par (xs : List Nat) (t : Triple) :
    symTensorAt xs t.1 t.2.1 t.2.2 = par xs (fun x => entry t (small x).val) := by
  simp only [entry_small]
  change xs.foldl (fun b x => b ^^ entry t x) false = _
  simp [fold_as_par]

private theorem par_filter (l : List Point) (v : Point → Bool) (t : Triple) :
    par ((l.filter v).map (fun p => p.val+1)) (entry t) =
      lin l (fun p => entry t (p.val+1)) v := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : v x <;> simp [e, par, lin] at ih ⊢ <;> rw [ih]

private theorem raw_unit : ∀ c : Mask,
    raw (unitCol c) = if c.val = 0 then [] else [c.val] := by decide +kernel

private theorem unit_entry (c : Mask) (t : Triple) :
    lin points (fun p => entry t (p.val+1)) (unitCol c) = entry t c.val := by
  rw [← par_filter]
  change par (raw (unitCol c)) _ = _
  rw [raw_unit]
  split <;> rename_i h
  · rw [h]; simp [par, entry, bitAt]
  · simp [par]

private theorem tensor_raw (xs : List Nat) (t : Triple) :
    symTensorAt (raw (support xs)) t.1 t.2.1 t.2.2 = symTensorAt xs t.1 t.2.1 t.2.2 := by
  rw [tensor_par, tensor_par]; simp only [entry_small]; unfold raw
  rw [par_filter]
  induction xs with
  | nil => exact lin_zero _ _
  | cons x xs ih =>
    change lin points _ (fun p => unitCol (small x) p ^^ support xs p) = _
    rw [lin_add, unit_entry, ih, par, entry_small]

private theorem count_add (l : List Point) (v w : Point → Bool) :
    l.countP v + l.countP w =
      l.countP (fun p => v p ^^ w p) + 2 * l.countP (fun p => v p && w p) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases hv : v p <;> cases hw : w p <;> simp [hv, hw] <;> omega

private theorem unit_weight : ∀ c : Mask, weight (unitCol c) ≤ 1 := by decide +kernel

private theorem weight_le (xs : List Nat) : weight (support xs) ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hc := count_add points (unitCol (small x)) (support xs)
    have hu := unit_weight (small x)
    unfold weight at *
    change points.countP (fun p => unitCol (small x) p ^^ support xs p) ≤ xs.length + 1
    omega

/-- Each nonempty mask of degree at most three has a representative ordered
triple, repeating its last coordinate to fill the triple. -/
private def low : List Triple := [
  (0,0,0), (1,1,1), (2,2,2), (3,3,3), (4,4,4), (5,5,5),
  (0,1,1), (0,2,2), (0,3,3), (0,4,4), (0,5,5), (1,2,2),
  (1,3,3), (1,4,4), (1,5,5), (2,3,3), (2,4,4), (2,5,5),
  (3,4,4), (3,5,5), (4,5,5), (0,1,2), (0,1,3), (0,1,4),
  (0,1,5), (0,2,3), (0,2,4), (0,2,5), (0,3,4), (0,3,5),
  (0,4,5), (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
  (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5) ]
private def tripleMask (t : Triple) : Nat :=
  (2^t.1.val ||| 2^t.2.1.val) ||| 2^t.2.2.val
/-- The degree-four, -five and -six representatives. -/
private def high : Vector Nat 22 := #v[15, 23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]
private abbrev Gen := Fin 22
private def gens := List.finRange 22
private def down (m : Nat) (p : Point) := subset (p.val + 1) m
private def gen (g : Gen) := down high[g]
private def highMoment (xs : List Nat) (g : Gen) :=
  par xs (fun x => subset high[g] (small x).val)
private def lowMoment (xs : List Nat) (t : Triple) :=
  par xs (fun x => entry t (small x).val)

/-- Möbius inversion over F₂ on the six-cube, checked on a single column.
The zero column contributes nothing at each nonzero point. -/
private theorem inversion_unit : ∀ (c : Mask) (p : Point),
    unitCol c p =
    (lin low (fun t => down (tripleMask t) p) (fun t => entry t c.val) ^^
     lin gens (fun g => gen g p) (fun g => subset high[g] c.val)) := by decide +kernel

private theorem inversion (xs : List Nat) (p : Point) :
    support xs p =
    (lin low (fun t => down (tripleMask t) p) (lowMoment xs) ^^
     lin gens (fun g => gen g p) (highMoment xs)) := by
  induction xs with
  | nil =>
    change false = (lin low _ (fun _ => false) ^^ lin gens _ (fun _ => false))
    rw [lin_zero, lin_zero]
    rfl
  | cons x xs ih =>
    change (unitCol (small x) p ^^ support xs p) = (_ ^^ _)
    rw [inversion_unit, ih]
    unfold lowMoment highMoment
    simp only [par, lin_add, Bool.xor_assoc]
    rw [Bool.xor_left_comm (lin gens _ _)]

private theorem decomposition (xs : List Nat) (h : HasSameSignature 6 gf2p2_target xs)
    (p : Point) :
    support xs p = (support gf2p2_target p ^^
      lin gens (fun g => gen g p) (fun g => highMoment xs g ^^ highMoment gf2p2_target g)) := by
  have same : lowMoment xs = lowMoment gf2p2_target := by
    funext t
    exact (tensor_par xs t).symm.trans ((h t.1 t.2.1 t.2.2).trans (tensor_par _ t))
  rw [inversion xs, inversion gf2p2_target, same, lin_add]
  generalize lin low _ _ = a
  generalize lin gens _ (highMoment xs) = b
  generalize lin gens _ (highMoment gf2p2_target) = c
  cases a <;> cases b <;> cases c <;> rfl

private def meet (v w : Point → Bool) := weight (fun p => v p && w p)
private def Good (v : Point → Bool) :=
  (weight v % 4 = 1 ∨ weight v % 4 = 2) ∧
  ∀ g : Gen, meet v (gen g) % 2 = weight v % 2

private theorem target_residue :
    (weight (support gf2p2_target) % 4 = 1 ∨ weight (support gf2p2_target) % 4 = 2) := by
  decide +kernel
private theorem target_intersections : ∀ g : Gen,
    meet (support gf2p2_target) (gen g) % 2 = weight (support gf2p2_target) % 2 := by
  decide +kernel
private theorem generator_weight : ∀ g : Gen, weight (gen g) % 4 = 3 := by decide +kernel
private theorem generator_pairs : ∀ g h : Gen, meet (gen g) (gen h) % 2 = 1 := by decide +kernel

private theorem add_good (v : Point → Bool) (g : Gen) (hv : Good v) :
    Good (fun p => v p ^^ gen g p) := by
  have hw : weight v + weight (gen g) =
      weight (fun p => v p ^^ gen g p) + 2 * meet v (gen g) := count_add _ _ _
  obtain ⟨hres, hinter⟩ := hv
  have hvg := hinter g
  have hg := generator_weight g
  refine ⟨by omega, ?_⟩
  intro h
  have hpair := generator_pairs g h
  have hprior := hinter h
  have hi := count_add points (fun p => v p && gen h p) (fun p => gen g p && gen h p)
  change meet v (gen h) + meet (gen g) (gen h) =
      weight (fun p => (v p && gen h p) ^^ (gen g p && gen h p)) + 2 * _ at hi
  simp only [meet, Bool.and_xor_distrib_right]
  omega

private def shifted (v : Point → Bool) (coeff : Gen → Bool) (l : List Gen) (p : Point) :=
  v p ^^ lin l (fun g => gen g p) coeff

private theorem shifted_good (v : Point → Bool) (hv : Good v) (coeff : Gen → Bool)
    (l : List Gen) : Good (shifted v coeff l) := by
  induction l with
  | nil =>
    have eqn : shifted v coeff [] = v := by
      funext p
      simp [shifted, lin, par]
    rw [eqn]; exact hv
  | cons g rest ih =>
    cases hc : coeff g with
    | false =>
      have eqn : shifted v coeff (g :: rest) = shifted v coeff rest := by
        funext p
        simp [shifted, lin, par, hc]
      rw [eqn]; exact ih
    | true =>
      have eqn : shifted v coeff (g :: rest) =
          (fun p => shifted v coeff rest p ^^ gen g p) := by
        funext p
        simp only [shifted, lin, par, hc, Bool.and_true, Bool.xor_assoc]
        rw [Bool.xor_comm (gen g p)]
      rw [eqn]
      exact add_good _ _ ih

/-- The residue constraint holds for the parity-reduced support. An unreduced
list may contain zero columns, duplicate columns, or bits beyond bit five. -/
theorem optimal_of_lower
    (lower : ∀ cols : List Nat, HasSameSignature 6 gf2p2_target cols → 16 ≤ cols.length) :
    (∀ cols : List Nat, HasSameSignature 6 gf2p2_target cols → 17 ≤ cols.length) ∧
    (∃ cols : List Nat, HasSameSignature 6 gf2p2_target cols ∧ cols.length = 17) := by
  constructor
  · intro xs h
    have raw_sig : HasSameSignature 6 gf2p2_target (raw (support xs)) := by
      intro i j k
      exact (tensor_raw xs (i,j,k)).trans (h i j k)
    have hl := lower _ raw_sig
    have hr : (raw (support xs)).length = weight (support xs) := by
      simp [raw, weight, List.countP_eq_length_filter]
    have hd : support xs = shifted (support gf2p2_target)
        (fun g => highMoment xs g ^^ highMoment gf2p2_target g) gens :=
      funext (decomposition xs h)
    have hg : Good (support xs) := by
      rw [hd]
      exact shifted_good _ ⟨target_residue, target_intersections⟩ _ _
    have hs := hg.1
    have hw := weight_le xs
    omega
  · exact ⟨gf2p2_target, fun _ _ _ => rfl, rfl⟩

end PdcParametricGF.GF4Certificate
