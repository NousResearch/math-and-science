import Lemmas.QuadChartMP
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Large
open Sparse
set_option maxHeartbeats 600000
def imageBits (q : Nat → Nat) : Row → Nat
| [] => 0
| (k,v)::r => if v%2 = 1 then q k ^^^ imageBits q r else imageBits q r
def bitZ (x j : Nat) : ℤ := if x.testBit j then 1 else 0
def dot (q : Nat → Nat) (j : Nat) : Row → ℤ
| [] => 0
| (k,v)::r => v * bitZ (q k) j + dot q j r
private lemma bit_xor (a b j : Nat) : (bitZ (a ^^^ b) j : ZMod 2) = (bitZ a j : ZMod 2) + (bitZ b j : ZMod 2) := by
  simp only [bitZ,Nat.testBit_xor]; cases a.testBit j <;> cases b.testBit j <;> decide
lemma bits_dot (q : Nat → Nat) (j : Nat) (r : Row) : (dot q j r : ZMod 2) = (bitZ (imageBits q r) j : ZMod 2) := by
  induction r with
  | nil => simp [dot,imageBits,bitZ]
  | cons p r ih =>
    rcases p with ⟨k,v⟩
    have hv := ZMod.intCast_mod v 2
    simp only [Nat.cast_ofNat] at hv
    simp only [dot,imageBits,Int.cast_add,Int.cast_mul,ih]
    split_ifs with h
    · rw [←hv,h,Int.cast_one,one_mul,bit_xor]
    · have h0 : v%2=0 := by omega
      rw [←hv,h0,Int.cast_zero,zero_mul,zero_add]
private lemma dot_eq (q : Nat → Nat) (j : Nat) (s : Finset Nat) (r : Row) (hs : ∀ a ∈ r, a.1 ∈ s) : dot q j r = ∑ k ∈ s, val r k * bitZ (q k) j := by
  induction r with
  | nil => simp [dot,val]
  | cons p r ih =>
    rcases p with ⟨k,v⟩; rw [dot,ih (fun a h => hs a (.tail _ h))]
    simp only [val,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    have hk := hs (k,v) (.head _)
    simp only [ite_mul,zero_mul]; simp [hk]
noncomputable def testMap {n : Nat} (s : Finset Nat) (q : Nat → Nat) : (Nat → ℂ) →ₗ[ℂ] Fin n → ℂ :=
  LinearMap.pi fun j => ∑ k ∈ s, (bitZ (q k) j : ℂ) • (LinearMap.proj k : (Nat → ℂ) →ₗ[ℂ] ℂ)
lemma map_vec {n : Nat} (s : Finset Nat) (q : Nat → Nat) (r : Row) (hs : ∀ a ∈ r, a.1 ∈ s) (j : Fin n) : testMap s q (vec r) j = (dot q j r : ℂ) := by
  rw [dot_eq _ _ _ _ hs]; simp [testMap,vec,LinearMap.sum_apply,mul_comm]
lemma lowerLI {n : Nat} (r : Fin n → Row) (q : Nat → Nat) (h : ∀ i, imageBits q (r i) = 2^i.val) : LinearIndependent ℂ (fun i => vec (r i)) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => dot q j (r i)
  have he : (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
    ext i j
    change (dot q j (r i) : ZMod 2) = _
    rw [bits_dot,h]; simp [bitZ,Nat.testBit_two_pow,Matrix.one_apply,Fin.ext_iff]
  have hd : A.det ≠ 0 := by
    intro hz
    have e := (Int.castRingHom (ZMod 2)).map_det A
    rw [he,hz,map_zero,Matrix.det_one] at e
    exact zero_ne_one e
  have hd' : ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0 := by rw [←RingHom.map_det]; change (A.det : ℂ) ≠ 0; exact_mod_cast hd
  let s := Finset.univ.biUnion (fun i => ((r i).map Prod.fst).toFinset)
  apply LinearIndependent.of_comp (testMap (n:=n) s q)
  convert Matrix.linearIndependent_rows_of_det_ne_zero hd' using 1
  ext i j
  change testMap s q (vec (r i)) j = (dot q j (r i) : ℂ)
  exact map_vec s q _ (by intro a ha; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩) j
lemma lower {n : Nat} (rs : List Row) (r : Fin n → Row) (hm : ∀ i, r i ∈ rs) (q : Nat → Nat) (h : ∀ i, imageBits q (r i) = 2^i.val) : n ≤ Module.finrank ℂ (space rs) := by
  have : Module.Finite ℂ (space rs) := Module.Finite.span_of_finite ℂ (rs.finite_toSet.image vec)
  have hl := finrank_span_eq_card (lowerLI r q h)
  rw [Fintype.card_fin] at hl
  rw [←hl]; apply Submodule.finrank_mono
  apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨r i,hm i,rfl⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.Large
