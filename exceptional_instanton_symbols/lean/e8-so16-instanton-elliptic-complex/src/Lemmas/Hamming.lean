import Lemmas.TwoSupport
namespace E8So16InstantonComplex
private def bitN (a : ℕ) (i : Fin 8) := (a >>> i.val) % 2
private lemma bit_xor (a b : ℕ) (i : Fin 8) : bitN (a ^^^ b) i = if bitN b i = 1 then 1 - bitN a i else bitN a i := by
  have h (n : ℕ) : n.testBit i = decide (bitN n i = 1) := by
    unfold bitN
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  have e := Nat.testBit_xor a b i
  simp only [h] at e
  rcases Nat.mod_two_eq_zero_or_one ((a ^^^ b) >>> i.val) with f|f <;> rcases Nat.mod_two_eq_zero_or_one (a >>> i.val) with f'|f' <;> rcases Nat.mod_two_eq_zero_or_one (b >>> i.val) with f''|f'' <;> simp_all [bitN]
private theorem popBits : ∀ n : Fin 256, pop8 n = ∑ i : Fin 8, bitN n i := by decide +kernel
private theorem small : ∀ i : Fin 128, splitMask i < 2^8 := by decide +kernel
private theorem hamEq (s t : IncTuple 2) (m : Fin 128) (h : ∀ i, mass s i = mass t i) : (∑ j : Fin 2, pop8 (splitMask (s.1 j) ^^^ splitMask m)) = ∑ j : Fin 2, pop8 (splitMask (t.1 j) ^^^ splitMask m) := by
  have H (i : Fin 128) : pop8 (splitMask i ^^^ splitMask m) = ∑ b : Fin 8, bitN (splitMask i ^^^ splitMask m) b := popBits ⟨_, Nat.xor_lt_two_pow (small i) (small m)⟩
  simp_rw [H,bit_xor]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  have e := h i
  simp only [mass, Fin.sum_univ_two] at e
  simp only [Fin.sum_univ_two, bitN]
  by_cases hm : (splitMask m >>> i.val) % 2 = 1 <;> simp only [hm,ite_true,ite_false] <;> omega

theorem hamming_homogeneous : HammingHomogeneous := by
  obtain ⟨wt,h⟩ := quadratic_homogeneous
  intro m g s t hs ht
  exact hamEq s t m fun i => (h g s hs i).trans (h g t ht i).symm
end E8So16InstantonComplex
