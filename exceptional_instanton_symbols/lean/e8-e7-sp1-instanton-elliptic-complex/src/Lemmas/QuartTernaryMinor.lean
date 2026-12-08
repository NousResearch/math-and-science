import Lemmas.QuartLargeData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Ternary
open Sparse
set_option maxHeartbeats 600000
abbrev V3 := Nat × Nat
def rm (a b : Nat) := a ^^^ (a &&& b)
def plus (a b : V3) : V3 :=
  let ap := rm a.1 a.2; let an := rm a.2 a.1; let bp := rm b.1 b.2; let bn := rm b.2 b.1
  let az := a.1 ^^^ a.2; let bz := b.1 ^^^ b.2
  (rm ap bz ||| rm bp az ||| (an &&& bn), rm an bz ||| rm bn az ||| (ap &&& bp))
def digit (a : V3) (j : Nat) : ZMod 3 := (Large.bitZ a.1 j : ZMod 3) - (Large.bitZ a.2 j : ZMod 3)
lemma digit_plus (a b : V3) (j : Nat) : digit (plus a b) j = digit a j + digit b j := by
  simp only [digit,plus,rm,Large.bitZ,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
  cases a.1.testBit j <;> cases a.2.testBit j <;> cases b.1.testBit j <;> cases b.2.testBit j <;> decide
lemma digit_neg (a : V3) (j : Nat) : digit a.swap j = -digit a j := by simp [digit]
def image (q : Nat → V3) : Row → V3
| [] => (0,0)
| (k,v)::r => let t := image q r; if v % 3 = 1 then plus (q k) t else if v % 3 = 2 then plus (q k).swap t else t
abbrev dot (q : Nat → V3) (j : Nat) (r : Row) : ℤ := Large.dot (fun k => (q k).1) j r - Large.dot (fun k => (q k).2) j r
lemma image_dot (q : Nat → V3) (j : Nat) (r : Row) : (dot q j r : ZMod 3) = digit (image q r) j := by
  induction r with
  | nil => simp [dot,Large.dot,image,digit,Large.bitZ]
  | cons p r ih =>
    rcases p with ⟨k,v⟩
    have st : dot q j ((k,v)::r) = v*(Large.bitZ (q k).1 j - Large.bitZ (q k).2 j) + dot q j r := by unfold dot; rw [Large.dot,Large.dot]; ring
    have hv := ZMod.intCast_mod v 3
    simp only [Nat.cast_ofNat] at hv
    rw [st,Int.cast_add,Int.cast_mul,Int.cast_sub,ih,←hv]
    change ((v%3 : ℤ) : ZMod 3)*digit (q k) j + _ = _
    rw [image]; split_ifs with h h'
    · rw [h,digit_plus]; simp
    · rw [h',digit_plus,digit_neg,show ((2:ℤ):ZMod 3) = -1 by decide,neg_one_mul]
    · have h0 : v%3=0 := by omega
      simp [h0]
lemma lowerLI {n : Nat} (r : Fin n → Row) (q : Nat → V3) (h : ∀ i, image q (r i) = (2^i.val,0)) : LinearIndependent ℂ (fun i => vec (r i)) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => dot q j (r i)
  have he : (Int.castRingHom (ZMod 3)).mapMatrix A = 1 := by
    ext i j; change (dot q j (r i) : ZMod 3) = _
    rw [image_dot,h]; simp [digit,Large.bitZ,Nat.testBit_two_pow,Matrix.one_apply,Fin.ext_iff]
  have hd : A.det ≠ 0 := by
    intro hz; have e := (Int.castRingHom (ZMod 3)).map_det A; rw [he,hz,map_zero,Matrix.det_one] at e; exact zero_ne_one e
  have hd' : ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0 := by rw [←RingHom.map_det]; change (A.det : ℂ) ≠ 0; exact_mod_cast hd
  let s := Finset.univ.biUnion (fun i => ((r i).map Prod.fst).toFinset)
  let F := Large.testMap (n:=n) s (fun k => (q k).1) - Large.testMap (n:=n) s (fun k => (q k).2)
  apply LinearIndependent.of_comp F
  convert Matrix.linearIndependent_rows_of_det_ne_zero hd' using 1
  ext i j
  have hs : ∀ a ∈ r i, a.1 ∈ s := by intro a ha; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩
  change Large.testMap s _ (vec (r i)) j - Large.testMap s _ (vec (r i)) j = (dot q j (r i) : ℂ)
  rw [Large.map_vec _ _ _ hs,Large.map_vec _ _ _ hs]; simp [dot]
def test (d : Bool) (w ids : Nat) (q : Nat → V3) (i : Nat) := let (g,a,b) := Large.idAt ids i; Large.testID d w (g,a,b) && image q (MP.ar4 d g a b) == (1<<<i,0)
lemma lower {d w ids q n} (h : ∀ i : Fin n, test d w ids q i.val = true) : n ≤ Module.finrank ℂ (space (quartBlock d w)) := by
  rw [blockEq,MP.same]; let r (i : Fin n) := let s := Large.idAt ids i; MP.ar4 d s.1 s.2.1 s.2.2
  have hm (i : Fin n) : r i ∈ MP.rows d w := List.mem_map.mpr ⟨Large.idAt ids i,Large.id_ok (Bool.and_eq_true_iff.mp (h i)).1,rfl⟩
  have hi := lowerLI r q (fun i => (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h i)).2).trans (by simp [Nat.shiftLeft_eq]))
  let rs := MP.rows d w
  have : Module.Finite ℂ (space rs) := Module.Finite.span_of_finite ℂ (rs.finite_toSet.image vec)
  have hl := finrank_span_eq_card hi; rw [Fintype.card_fin] at hl
  rw [←hl]; apply Submodule.finrank_mono
  apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨r i,hm i,rfl⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.Ternary
