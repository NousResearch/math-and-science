import Lemmas.EvenCrossGrid
import Lemmas.EvenFiberPencil
import Lemmas.EvenTotalTangents

open Finset

theorem srEvenArc {F : Type} [Field F] [Fintype F] (hq : 5 < Fintype.card F) (he : Even (Fintype.card F)) (f : Fˣ → F) (h : SRarc f) : ∃ s b : F, ∀ a c : F, (∃! u : Fˣ, f u=a*(u:F)+c) → a=s ∨ c=b := by
  classical
  let _ : CharP F 2 := CharP.congr (ringChar F) (FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp he))
  have odd : Odd (Fintype.card Fˣ) := by
    apply Nat.odd_iff.mpr
    have hc := Fintype.card_eq_card_units_add_one (α := F)
    have he' := Nat.even_iff.mp he
    omega
  have hn : ¬ Fintype.card F - 1 ∣ 1 := fun hh => by have := Nat.dvd_one.mp hh; omega
  have hz : (∑ u:Fˣ, (u:F)) = 0 := by simpa [hn] using FiniteField.sum_pow_units F 1
  have hi : (∑ u:Fˣ, (u:F)⁻¹) = 0 := (Fintype.sum_equiv (Equiv.inv Fˣ) (fun u:Fˣ => (u:F)⁻¹) (fun u:Fˣ => (u:F)) (by simp)).trans hz
  let b := ∑ u, f u
  let s := ∑ u, f u / (u:F)
  let T (a c : F) := if (srEvenFiber f a c).card = 1 then 1 else (0 : ℕ)
  have rows (a : F) : 3 ≤ (∑ c, T a c) + 2 * T a b := by
    have hb : (∑ u : Fˣ, (f u - a * (u:F))) = b := by simp [b, sum_sub_distrib, ← mul_sum,hz]
    have H := srEvenFiberPencil (fun u : Fˣ => f u - a * (u:F)) odd (srEvenFiberSmall f h a)
    dsimp only at H
    rw [hb] at H
    exact H
  have cols (c : F) : 3 ≤ (∑ a, T a c) + 2 * T s c := by
    let g (u : Fˣ) := (f u - c) / (u:F)
    have fibers (a : F) : (univ.filter fun u => g u = a) = srEvenFiber f a c := by
      ext u; simp only [srEvenFiber, mem_filter,mem_univ,true_and,g,div_eq_iff (Units.ne_zero u)]
      constructor <;> intro k <;> linear_combination k
    have hs : (∑ u, g u) = s := by
      simp only [g,s,sub_div,sum_sub_distrib]; simp only [div_eq_mul_inv,← mul_sum,hi,mul_zero,sub_zero]
    have H := srEvenFiberPencil g odd (fun a => (fibers a) ▸ srEvenFiberSmall f h a c)
    dsimp only at H
    simp_rw [fibers,hs] at H
    exact H
  refine ⟨s,b,?_⟩
  intro a c hsing
  apply srEvenCrossGrid T s b (srEvenTotalTangents f h) rows cols a c
  have hc : (srEvenFiber f a c).card = 1 := by
    rw [card_eq_one_iff_existsUnique]; simpa [srEvenFiber, sub_eq_iff_eq_add, add_comm] using hsing
  simp [T,hc]
