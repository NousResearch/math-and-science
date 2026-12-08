import Lemmas.Frozen

namespace E6InstantonComplex

theorem injectiveFirst (ξ : V) (h : ξ ≠ 0) : (d0 ξ).ker = ⊥ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 54, ξ i ≠ 0 := by
    by_contra! hz
    exact h (by ext j; exact hz j)
  let s : IncTuple 1 := ⟨fun _ => i, by intro a b hab; omega⟩
  refine le_antisymm ?_ bot_le
  intro ω hω
  change d0 ξ ω = 0 at hω
  change ω = 0
  ext t
  have hcoord := congrArg (fun w : Form 1 => w s) hω
  change (∑ j : Fin 1, (-1 : ℝ) ^ (j : ℕ) * ξ (s.1 j) * ω ⟨s.1 ∘ j.succAbove, s.2.comp (Fin.strictMono_succAbove j)⟩) = 0 at hcoord
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul] at hcoord
  let u : IncTuple 0 := ⟨s.1 ∘ (0 : Fin 1).succAbove, s.2.comp (Fin.strictMono_succAbove 0)⟩
  change ξ i * ω u = 0 at hcoord
  change ω t = 0
  rw [Subsingleton.elim t u]
  exact (mul_eq_zero.mp hcoord).resolve_left hi

end E6InstantonComplex
