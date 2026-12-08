import Lemmas.BicolorRelations

namespace CartanClassicalInstantonSymbols
namespace Bicolor

variable {k : ℕ} {E : Type*} [LinearOrder E]
/-- Polynomial exponent and increasing exterior basis tuple. -/
abbrev Key (k : ℕ) (E : Type*) [LinearOrder E] := Fin (k+1) × (Fin k ↪o E)
abbrev Model (k : ℕ) (E : Type*) [LinearOrder E] := Key k E →₀ ℂ

def sortedEmb (x : Fin k → E) (h : Function.Injective x) : Fin k ↪o E :=
  OrderEmbedding.ofStrictMono (x ∘ Tuple.sort x) ((Tuple.monotone_sort x).strictMono_of_injective (h.comp (Tuple.sort x).injective))

/-- Straighten a bare word with prescribed exponent: a repetition is zero. -/
noncomputable def normal (a : Fin (k+1)) (x : Fin k → E) : Model k E := by
  classical
  exact if h : Function.Injective x then sgn (Tuple.sort x) • Finsupp.single (a, sortedEmb x h) (1 : ℂ) else 0

theorem sort_mul (x : Fin k → E) (hx : Function.Injective x) (p : Equiv.Perm (Fin k)) :
    p * Tuple.sort (x ∘ p) = Tuple.sort x := by
  have h : Monotone (x ∘ (p * Tuple.sort (x ∘ p) : Equiv.Perm (Fin k))) := Tuple.monotone_sort (x ∘ p)
  exact Equiv.Perm.ext (fun i => hx (congrFun (Tuple.unique_monotone h (Tuple.monotone_sort x)) i))

theorem sort_sign_comp (x : Fin k → E) (hx : Function.Injective x) (p : Equiv.Perm (Fin k)) :
    sgn (Tuple.sort (x ∘ p)) = sgn p * sgn (Tuple.sort x) := by
  have hh : Tuple.sort (x ∘ p) = p⁻¹ * Tuple.sort x := by rw [← sort_mul x hx p, inv_mul_cancel_left]
  rw [hh, sgn_mul, sgn_inv]

theorem sortedEmb_comp (x : Fin k → E) (hx : Function.Injective x) (p : Equiv.Perm (Fin k)) :
    sortedEmb (x ∘ p) (hx.comp p.injective) = sortedEmb x hx := by
  ext i
  exact congrArg x (Equiv.congr_fun (sort_mul x hx p) i)

theorem sort_of_strict (x : Fin k ↪o E) : Tuple.sort (x : Fin k → E) = 1 := by
  apply Equiv.Perm.ext; intro i
  exact x.injective (congrFun (Tuple.unique_monotone (Tuple.monotone_sort (x : Fin k → E)) (τ := 1) x.monotone) i)

@[simp] theorem normal_increasing (a : Fin (k+1)) (x : Fin k ↪o E) : normal a x = Finsupp.single (a,x) 1 := by
  classical
  have hh : sortedEmb (x : Fin k → E) x.injective = x := by ext i; change x (Tuple.sort (x : Fin k → E) i) = x i; rw [sort_of_strict]; rfl
  simp [normal, x.injective, hh, sort_of_strict]
end Bicolor

open Bicolor in
theorem bicolor_normal_perm {k : ℕ} {E : Type*} [LinearOrder E] (p : Equiv.Perm (Fin k)) (a : Fin (k+1)) (x : Fin k → E) :
    normal a (x ∘ p) = sgn p • normal a x := by
  classical
  by_cases hx : Function.Injective x
  · simp [normal, hx, hx.comp p.injective, sortedEmb_comp x hx p, sort_sign_comp x hx p]
  · have hh : ¬ Function.Injective (x ∘ p) := by
      intro h; apply hx; intro i j hij
      have he : p.symm i = p.symm j := h (by simpa using hij : (x ∘ p) (p.symm i) = (x ∘ p) (p.symm j))
      exact p.symm.injective he
    simp [normal, hx, hh]
end CartanClassicalInstantonSymbols
