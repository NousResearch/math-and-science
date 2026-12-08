import Lemmas.QuarticSparseCached
namespace E8So16InstantonComplex.QuarticSparse
open Sparse
/-- Replay after discarding structurally empty columns at each pivot. -/
def trimmed {n} : List (Fin n) → List (Row n) → Option ℕ
 | [], X => if X.all List.isEmpty then some 0 else none
 | i::t, X => match X.find? (fun p => val p i != 0) with
   | none => trimmed t X
   | some p => (trimmed t ((X.map (kill i p)).filter (fun x => !x.isEmpty))).map Nat.succ
lemma trim_space {n} (X : List (Row n)) : space (X.filter (fun x => !x.isEmpty)) = space X := by
  apply le_antisymm
  · apply space_le.mpr; intro x h; exact mem_space (List.mem_filter.mp h).1
  · apply space_le.mpr; intro x h; by_cases hz : x=[]
    · subst x; have he : vec (n:=n) [] = 0 := by ext k; simp [vec,val]
      rw [he]; exact Submodule.zero_mem _
    · apply mem_space; apply List.mem_filter.mpr; exact ⟨h,by simpa [List.isEmpty_iff] using hz⟩
lemma trimmed_sound {n} (s : List (Fin n)) (X : List (Row n)) (r : ℕ) (h : trimmed s X = some r) : Module.finrank ℂ (space X) = r := by
  induction s generalizing X r with
  | nil => exact replay_sound [] X r h
  | cons i t ih =>
    simp only [trimmed] at h; split at h
    · exact ih _ _ h
    · rename_i p he; have hp := List.mem_of_find?_eq_some he; have hn : val p i ≠ 0 := by simpa using List.find?_some he
      cases hg : trimmed t ((X.map (kill i p)).filter (fun x => !x.isEmpty)) with
      | none => simp [hg] at h
      | some z => simp [hg] at h; subst r; rw [kill_rank i p X hp hn,← trim_space]; exact congrArg (· + 1) (ih _ _ hg)
lemma mat_rank_space {n} (X : List (Row n)) : (mat X).rank = Module.finrank ℂ (space X) := by
  have he : Set.range (mat X).transpose.col = {u | ∃ x ∈ X, vec x = u} := by
    ext z; constructor
    · rintro ⟨i,rfl⟩; exact ⟨X.get i, X.get_mem i,rfl⟩
    · rintro ⟨x,hx,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx; exact ⟨i,rfl⟩
  rw [← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols,he]; rfl
theorem trimmed_rank (d w p r) (h : trimmed p (fastInput d w) = some r) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = r := by rw [rank_input,← fast_eq,mat_rank_space]; exact trimmed_sound _ _ _ h
end E8So16InstantonComplex.QuarticSparse
