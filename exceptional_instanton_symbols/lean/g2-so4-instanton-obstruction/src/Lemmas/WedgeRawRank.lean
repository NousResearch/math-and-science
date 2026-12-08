import Lemmas.Data
import Lemmas.WedgeMatrix
import Lemmas.WedgeElim
namespace G2So4InstantonObstruction
namespace WElim
lemma raw_rank {ι κ : Type} [Fintype κ] {n : ℕ} (a : Fin n → ι) (ha : Function.Surjective a) {R : Type} [CommRing R] [DecidableEq R] (φ : R →+* ℝ) (hf : Function.Injective φ) (M : Matrix ι κ ℝ) (v : κ → Vector R n) (l : List κ) (hall : ∀ j, j ∈ l) (hv : ∀ j k, φ ((v j).get k) = M (a k) j) : M.rank = count (l.map v) := by
  obtain ⟨b,hb⟩ := ha.hasRightInverse
  have hsub : (M.submatrix a id).rank = M.rank := by
    apply le_antisymm (M.rank_submatrix_le a id)
    have h := (M.submatrix a id).rank_submatrix_le b id
    have he : (M.submatrix a id).submatrix b id = M := by ext i j; simp [Matrix.submatrix, hb i]
    rwa [he] at h
  have he : Set.range (M.submatrix a id).col = rval φ '' {x | x ∈ l.map v} := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨v j,List.mem_map_of_mem (hall j),funext (hv j)⟩
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨j,(funext (hv j)).symm⟩
  rw [← hsub, Matrix.rank_eq_finrank_span_cols, ← count_correct φ hf, space, he]
end WElim
end G2So4InstantonObstruction
