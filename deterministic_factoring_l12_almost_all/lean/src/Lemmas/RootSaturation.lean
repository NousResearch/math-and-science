import Mathlib

open Polynomial

private theorem satMultiplicity {k α : Type*} [Field k] [DecidableEq k]
    (a : k) (w : α → k) (t : Finset α) :
    rootMultiplicity a (∏ i ∈ t, (X - C (w i))^2) =
      2 * (∑ i ∈ t, if a = w i then 1 else 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    have hp : (∏ i ∈ t, (X - C (w i))^2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    have hb' := X_sub_C_ne_zero (w b)
    rw [Finset.prod_insert hb, Finset.sum_insert hb,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hb') hp), ih, pow_two,
      rootMultiplicity_mul (mul_ne_zero hb' hb'), rootMultiplicity_X_sub_C]
    omega

theorem V7.rootSaturation {k ι : Type*} [Field k] [DecidableEq k] [Fintype ι] (s : Finset k) (v : ι → k) (hd : (∏ i : ι, (Polynomial.X - Polynomial.C (v i))^2) ∣ (∏ x ∈ s, (Polynomial.X - Polynomial.C x)^2)) : Function.Injective v ∧ ∀ i, v i ∈ s := by
  classical
  have hn : (∏ x ∈ s, (X - C x)^2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have bound (a : k) : (Finset.univ.filter fun i => a = v i).card ≤
      (if a ∈ s then 1 else 0) := by
    have h := rootMultiplicity_le_rootMultiplicity_of_dvd hn hd a
    rw [satMultiplicity a v, satMultiplicity a (fun x : k => x) s,
      Finset.sum_ite_eq, Finset.sum_boole] at h
    simp only [Nat.cast_id] at h
    omega
  constructor
  · intro i j hij
    have h := bound (v i)
    have h' : (Finset.univ.filter fun l => v i = v l).card ≤ 1 :=
      h.trans (by split <;> decide)
    exact Finset.card_le_one_iff.mp h' (by simp) (by simpa using hij)
  · intro i
    by_contra hnmem
    have h := bound (v i)
    simp [hnmem] at h
    exact h rfl
