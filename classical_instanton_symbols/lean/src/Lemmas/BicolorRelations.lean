import Lemmas.BicolorColorCount

namespace CartanClassicalInstantonSymbols
namespace Bicolor

variable {k : ℕ} {E : Type*}
abbrev Word (k : ℕ) (E : Type*) := (Fin k → Bool) × (Fin k → E)
abbrev Free (k : ℕ) (E : Type*) := Word k E →₀ ℂ
noncomputable def letter (c : Fin k → Bool) (x : Fin k → E) : Free k E := Finsupp.single (c,x) 1

def Adj {k : ℕ} (p : Equiv.Perm (Fin k)) : Prop := ∃ i j : Fin k, j.val = i.val+1 ∧ p = Equiv.swap i j

noncomputable def sgn (p : Equiv.Perm (Fin k)) : ℂ := ((Equiv.Perm.sign p : ℤˣ) : ℤ)
@[simp] theorem sgn_one : sgn (1 : Equiv.Perm (Fin k)) = 1 := by simp [sgn]
@[simp] theorem sgn_mul (p r : Equiv.Perm (Fin k)) : sgn (p*r) = sgn p * sgn r := by simp [sgn]
@[simp] theorem sgn_inv (p : Equiv.Perm (Fin k)) : sgn p⁻¹ = sgn p := by simp [sgn]
theorem sgn_swap {i j : Fin k} (h : i ≠ j) : sgn (Equiv.swap i j) = -1 := by simp [sgn, Equiv.Perm.sign_swap h]
theorem Adj.sign {p : Equiv.Perm (Fin k)} (hp : Adj p) : sgn p = -1 := by
  obtain ⟨i,j,h,rfl⟩ := hp
  apply sgn_swap
  rintro rfl; omega

/-- The contexts are arbitrary, but a generator only changes two consecutive letters. -/
inductive Generator (k : ℕ) (E : Type*) : Free k E → Prop
| exterior (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (h : Adj p) :
  Generator k E (letter (c ∘ p) (x ∘ p) + letter c x)
| exchange (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (h : Adj p) :
  Generator k E (letter (c ∘ p) x - letter c x)

noncomputable def relations (k : ℕ) (E : Type*) : Submodule ℂ (Free k E) := Submodule.span ℂ {z | Generator k E z}
abbrev QuotSpace (k : ℕ) (E : Type*) := Free k E ⧸ relations k E
noncomputable def wordClass (c : Fin k → Bool) (x : Fin k → E) : QuotSpace k E := (relations k E).mkQ (letter c x)

theorem adjacent_induction {P : Equiv.Perm (Fin k) → Prop}
    (one : P 1) (mul : ∀ p r, P p → P r → P (p*r)) (adj : ∀ p, Adj p → P p) (p : Equiv.Perm (Fin k)) : P p := by
  cases k with
  | zero => simpa [Subsingleton.elim p 1] using one
  | succ n =>
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hp using Submonoid.closure_induction with
    | mem a h => obtain ⟨i,rfl⟩ := h; exact adj _ ⟨_,_,rfl,rfl⟩
    | one => exact one
    | mul a b _ _ ha hb => exact mul a b ha hb

theorem class_exchange_adj (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (hp : Adj p) :
    wordClass (c ∘ p) x = wordClass c x := by
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.subset_span (Generator.exchange c x p hp)

theorem class_exterior_adj (c : Fin k → Bool) (x : Fin k → E) (p : Equiv.Perm (Fin k)) (hp : Adj p) :
    wordClass (c ∘ p) (x ∘ p) = -wordClass c x := by
  apply eq_neg_of_add_eq_zero_left
  change (relations k E).mkQ _ + (relations k E).mkQ _ = 0
  rw [← map_add]; apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (Generator.exterior c x p hp)

theorem class_color_perm (p : Equiv.Perm (Fin k)) (c : Fin k → Bool) (x : Fin k → E) :
    wordClass (c ∘ p) x = wordClass c x := by
  induction p using adjacent_induction generalizing c with
  | one => rfl
  | mul p r hp hr => exact (hr (c ∘ p)).trans (hp c)
  | adj p hp => exact class_exchange_adj c x p hp
end Bicolor
open Bicolor in
theorem bicolor_class_perm {k : ℕ} {E : Type*} (p : Equiv.Perm (Fin k)) (c : Fin k → Bool) (x : Fin k → E) :
    wordClass c (x ∘ p) = sgn p • wordClass c x := by
  induction p using adjacent_induction generalizing x with
  | one => simp
  | mul p r hp hr =>
    change wordClass c ((x ∘ p) ∘ r) = _
    rw [hr, hp, sgn_mul, smul_smul, mul_comm]
  | adj p hp =>
    rw [← class_color_perm p c (x ∘ p), class_exterior_adj c x p hp, hp.sign, neg_one_smul]
end CartanClassicalInstantonSymbols
