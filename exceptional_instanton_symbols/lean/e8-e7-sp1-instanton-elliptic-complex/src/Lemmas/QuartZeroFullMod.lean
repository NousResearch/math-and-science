import Lemmas.QuartLargeMinor
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 1500000
abbrev Bits := Nat × Nat
def rm (a b : Nat) := a ^^^ (a &&& b)
def addB (x y : Bits) : Bits :=
  let a := rm x.1 x.2; let b := rm x.2 x.1
  let c := rm y.1 y.2; let d := rm y.2 y.1
  (rm a (c ||| d) ||| rm c (a ||| b) ||| (b &&& d),rm b (c ||| d) ||| rm d (a ||| b) ||| (a &&& c))
def digit (x : Bits) (j : Nat) : ℤ := Large.bitZ x.1 j - Large.bitZ x.2 j
lemma add_digit (x y : Bits) (j : Nat) : (digit (addB x y) j : ZMod 3) = (digit x j : ZMod 3) + (digit y j : ZMod 3) := by
  simp only [digit, Large.bitZ,addB,rm,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
  cases x.1.testBit j <;> cases x.2.testBit j <;> cases y.1.testBit j <;> cases y.2.testBit j <;> decide
def image (q : Nat → Bits) : Row → Bits
| [] => (0,0)
| (k,v)::r => let y := image q r; if v%3=0 then y else if v%3=1 then addB (q k) y else addB (q k).swap y
def dot (q : Nat → Bits) (j : Nat) : Row → ℤ
| [] => 0
| (k,v)::r => v * digit (q k) j + dot q j r
lemma image_dot (q : Nat → Bits) (j : Nat) (r : Row) : (dot q j r : ZMod 3) = (digit (image q r) j : ZMod 3) := by
  induction r with
  | nil => simp [dot,image,digit,Large.bitZ]
  | cons p r ih =>
    rcases p with ⟨k,v⟩
    have hv := ZMod.intCast_mod v 3
    simp only [Nat.cast_ofNat] at hv
    simp only [dot,image,Int.cast_add,Int.cast_mul,ih]
    rw [←hv]; split_ifs with h h'
    · simp [h]
    · simp [h',add_digit]
    · have h2 : v%3=2 := by omega
      have hm : (2 : ZMod 3) = -1 := by decide
      rw [h2,add_digit]; simp only [digit,Prod.swap,Int.cast_sub,Int.cast_ofNat,hm]; ring
noncomputable def testMap {n : Nat} (s : Finset Nat) (q : Nat → Bits) : (Nat → ℂ) →ₗ[ℂ] Fin n → ℂ :=
  LinearMap.pi fun j => ∑ k ∈ s, (digit (q k) j : ℂ) • (LinearMap.proj k : (Nat → ℂ) →ₗ[ℂ] ℂ)
lemma map_vec {n : Nat} (s : Finset Nat) (q : Nat → Bits) (r : Row) (hs : ∀ a ∈ r, a.1 ∈ s) (j : Fin n) : testMap s q (vec r) j = (dot q j r : ℂ) := by
  have hd (rr : Row) (h : ∀ a∈rr,a.1∈s) : dot q j rr = ∑ k ∈ s, val rr k * digit (q k) j := by
    induction rr with
    | nil => simp [dot,val]
    | cons p r ih =>
      rcases p with ⟨k,v⟩; rw [dot,ih (fun a ha => h a (.tail _ ha))]; simp only [val,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]; simp only [ite_mul,zero_mul]; simp [h (k,v) (.head _)]
  rw [hd _ hs]; simp [testMap,vec,LinearMap.sum_apply,mul_comm]
lemma lowerLI {n : Nat} (r : Fin n → Row) (q : Nat → Bits) (h : ∀ i, image q (r i) = (2^i.val,0)) : LinearIndependent ℂ (fun i => vec (r i)) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => dot q j (r i)
  have he : (Int.castRingHom (ZMod 3)).mapMatrix A = 1 := by
    ext i j; change (dot q j (r i) : ZMod 3) = _
    rw [image_dot,h]; simp [digit,Large.bitZ,Nat.testBit_two_pow,Matrix.one_apply,Fin.ext_iff]
  have hd : A.det ≠ 0 := by
    intro hz; have e := (Int.castRingHom (ZMod 3)).map_det A; rw [he,hz,map_zero,Matrix.det_one] at e; exact zero_ne_one e
  have hd' : ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0 := by rw [←RingHom.map_det]; change (A.det : ℂ) ≠ 0; exact_mod_cast hd
  let s := Finset.univ.biUnion (fun i => ((r i).map Prod.fst).toFinset)
  apply LinearIndependent.of_comp (testMap (n:=n) s q)
  convert Matrix.linearIndependent_rows_of_det_ne_zero hd' using 1
  ext i j; exact map_vec s q _ (by intro a ha; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩) j
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
