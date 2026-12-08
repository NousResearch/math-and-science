import Mathlib
namespace PostSethAttentionSpreadBarrier
def DisjointVec {D : ℕ} (a b : Fin D → Bool) : Prop :=
  ∀ i : Fin D, !(a i && b i) = true
structure SpreadBoundedGapEmbedding (m p d : ℕ) (Δ W : ℝ) where
  q : (Fin p → Bool) → (Fin (4 * m) → Bool) → (Fin d → ℝ)
  k : (Fin p → Bool) → (Fin (4 * m) → Bool) → (Fin d → ℝ)
  h : (Fin p → Bool) → (Fin (4 * m) → Bool) → ℝ
  hΔ : 0 < Δ
  hW : Δ ≤ W
  h_yes : ∀ a b, DisjointVec a b → ∃ μ, h μ a ≤ ∑ i : Fin d, q μ a i * k μ b i
  h_no : ∀ μ a b, ¬ DisjointVec a b → ∑ i : Fin d, q μ a i * k μ b i ≤ h μ a - Δ
  h_spread : ∀ μ a b₁ b₂, (∑ i : Fin d, q μ a i * k μ b₁ i) - (∑ i : Fin d, q μ a i * k μ b₂ i) ≤ W
end PostSethAttentionSpreadBarrier
abbrev SBRow (m : ℕ) := Fin m → Fin 6
abbrev SBCol (m : ℕ) := Fin m → Fin 4
abbrev SBCube (m : ℕ) := Fin m → Bool
def sbHit (u : Fin 6) (v : Fin 4) : Bool :=
  (if u.val < 2 then decide (v.val < 2) else if u.val < 4 then decide (v.val % 2 = 0) else decide (v.val = 0 ∨ v.val = 3)) != decide (u.val % 2 = 1)
def sbBits {m : ℕ} (u : SBRow m) (v : SBCol m) : SBCube m := fun j => sbHit (u j) (v j)
def sbRowBits {m : ℕ} (u : SBRow m) : Fin (4*m) → Bool := fun i => sbHit (u (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm i).1
def sbColBits {m : ℕ} (v : SBCol m) : Fin (4*m) → Bool := fun i => decide ((finProdFinEquiv.symm i).1 = v (finProdFinEquiv.symm i).2)
theorem sb_block_domain {m : ℕ} (hm : 1 ≤ m) : (∀ (u : SBRow m) (v : SBCol m), PostSethAttentionSpreadBarrier.DisjointVec (sbRowBits u) (sbColBits v) ↔ sbBits u v = fun _ => false) ∧ (∀ u : SBRow m, ∃ v : SBCol m, sbBits u v ≠ fun _ => false) := by
  constructor
  · intro u v
    constructor
    · intro hd
      funext j
      simpa [sbRowBits, sbColBits, sbBits] using hd (finProdFinEquiv (v j, j))
    · intro h i
      obtain ⟨⟨a,j⟩, rfl⟩ := finProdFinEquiv.surjective i
      by_cases ha : a = v j
      · subst a
        simpa [sbRowBits, sbColBits, sbBits] using congrFun h j
      · simp [sbRowBits, sbColBits, ha]
  · intro u
    let j : Fin m := ⟨0, hm⟩
    have ex : ∀ a : Fin 6, ∃ b : Fin 4, sbHit a b = true := by decide
    obtain ⟨b, hb⟩ := ex (u j)
    refine ⟨fun _ => b, fun e => ?_⟩
    have he : sbHit (u j) b = false := congrFun e j
    simp [hb] at he
