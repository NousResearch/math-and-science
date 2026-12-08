import Mathlib

namespace CartanClassicalInstantonSymbols
namespace Bicolor

/-- The exponent of the first polynomial variable. -/
def count {k : ℕ} (c : Fin k → Bool) : Fin (k+1) :=
  ⟨Fintype.card {i // c i = true}, Nat.lt_succ_of_le (by simpa using Fintype.card_subtype_le (fun i => c i = true))⟩

@[simp] theorem count_comp {k : ℕ} (c : Fin k → Bool) (p : Equiv.Perm (Fin k)) : count (c ∘ p) = count c := by
  apply Fin.ext
  exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := fun i => c i = true) p)

/-- Canonical coloring: the first `a` positions are true. -/
def prefixColor {k : ℕ} (a : Fin (k+1)) (i : Fin k) : Bool := decide (i.val < a.val)

@[simp] theorem count_prefix {k : ℕ} (a : Fin (k+1)) : count (prefixColor a) = a := by
  apply Fin.ext
  let e : {i : Fin k // prefixColor a i = true} ≃ Fin a.val :=
    { toFun := fun i => ⟨i.val.val, by simpa [prefixColor] using i.property⟩
      invFun := fun i => ⟨⟨i.val, by have := a.isLt; omega⟩, by simp [prefixColor]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)
end Bicolor

open Bicolor in
theorem bicolor_color_orbit {k : ℕ} (c d : Fin k → Bool) :
    count c = count d ↔ ∃ p : Equiv.Perm (Fin k), c ∘ p = d := by
  classical
  constructor
  · intro h
    have ht : Fintype.card {i // d i = true} = Fintype.card {i // c i = true} := congrArg Fin.val h.symm
    let et := Fintype.equivOfCardEq ht
    have hf : Fintype.card {i // ¬d i = true} = Fintype.card {i // ¬c i = true} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, ht]
    let ef := Fintype.equivOfCardEq hf
    let p := ((Equiv.sumCompl (fun i => d i = true)).symm.trans (et.sumCongr ef)).trans (Equiv.sumCompl (fun i => c i = true))
    refine ⟨p, funext fun i => ?_⟩
    by_cases hi : d i = true
    · simpa [p, Equiv.sumCompl_symm_apply_of_pos hi, hi] using (et ⟨i, hi⟩).property
    · simpa [p, Equiv.sumCompl_symm_apply_of_neg hi, Bool.eq_false_of_not_eq_true hi] using Bool.eq_false_of_not_eq_true (ef ⟨i, hi⟩).property
  · rintro ⟨p, rfl⟩; simp
end CartanClassicalInstantonSymbols
