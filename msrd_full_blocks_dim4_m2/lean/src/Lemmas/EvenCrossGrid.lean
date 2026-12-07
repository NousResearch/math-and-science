import Mathlib
open Finset

theorem srEvenCrossGrid {F : Type} [Fintype F] (T : F → F → ℕ) (s b : F) (tot : (∑ a : F, ∑ c : F, T a c) = 2 * (Fintype.card F - 1)) (rows : ∀ a, 3 ≤ (∑ c : F, T a c) + 2 * T a b) (cols : ∀ c, 3 ≤ (∑ a : F, T a c) + 2 * T s c) : ∀ a c, T a c ≠ 0 → a = s ∨ c = b := by
  classical
  let A := (univ : Finset F).erase s
  let C := (univ : Finset F).erase b
  let n := ∑ a ∈ A, ∑ c ∈ C, T a c
  let r := ∑ a ∈ A, T a b
  let t := ∑ c ∈ C, T s c
  have ha : A.card = Fintype.card F - 1 := by simp [A]
  have hc : C.card = Fintype.card F - 1 := by simp [C]
  have sr (a : F) : (∑ c ∈ C, T a c) + T a b = ∑ c, T a c := sum_erase_add _ _ (mem_univ b)
  have sc (c : F) : (∑ a ∈ A, T a c) + T s c = ∑ a, T a c := sum_erase_add _ _ (mem_univ s)
  have summ : n + r + (t + T s b) = 2 * (Fintype.card F - 1) := by
    change (∑ a ∈ A, ∑ c ∈ C, T a c) + (∑ a ∈ A, T a b) + ((∑ c ∈ C, T s c) + T s b) = _
    rw [← sum_add_distrib, sr s, ← tot, ← sum_erase_add univ (fun a => ∑ c, T a c) (mem_univ s)]
    simp_rw [sr]; rfl
  have hr := sum_le_sum (s := A) (fun a _ => rows a)
  simp only [← sr, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ha] at hr
  have ht := sum_le_sum (s := C) (fun c _ => cols c)
  simp only [← sc, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hc] at ht
  change (Fintype.card F - 1) * 3 ≤ n + r + 2*r at hr
  rw [sum_comm (s := C) (t := A)] at ht
  change (Fintype.card F - 1) * 3 ≤ n + t + 2*t at ht
  have hn : n = 0 := by omega
  intro a c h
  by_contra! hne
  have h₁ := single_le_sum (f := fun c => T a c) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne.2, mem_univ c⟩ : c ∈ C)
  have h₂ := single_le_sum (f := fun a => ∑ c ∈ C, T a c) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne.1, mem_univ a⟩ : a ∈ A)
  exact h (Nat.eq_zero_of_le_zero ((h₁.trans h₂ : T a c ≤ n).trans hn.le))
