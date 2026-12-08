import Lemmas.SparseIntegerRows
namespace E8So16InstantonComplex.Sparse
abbrev vec {n} (x : Row n) : Fin n → ℂ := fun i => (val x i : ℂ)
def space {n} (X : List (Row n)) := Submodule.span ℂ {u | ∃ x ∈ X, vec x = u}
lemma space_le {n} {X : List (Row n)} {S : Submodule ℂ (Fin n → ℂ)} : space X ≤ S ↔ ∀ x ∈ X, vec x ∈ S := by simp [space,Submodule.span_le,Set.subset_def]
lemma mem_space {n} {X : List (Row n)} {x : Row n} (h : x ∈ X) : vec x ∈ space X := (space_le.mp le_rfl) _ h
lemma vec_blend {n} (a b : ℤ) (x y : Row n) : vec (blend a b x y) = (a:ℂ) • vec x + (b:ℂ) • vec y := by ext i; simp [vec,val_blend]
def kill {n} (i : Fin n) (p x : Row n) : Row n := let b := val x i; if b=0 then x else blend (val p i) (-b) x p
lemma kill_at {n} (i : Fin n) (p x : Row n) : val (kill i p x) i = 0 := by unfold kill; dsimp only; split <;> simp_all [val_blend,mul_comm]
lemma kill_mem {n} (i : Fin n) (p x : Row n) (S : Submodule ℂ (Fin n → ℂ)) (hx : vec x ∈ S) (hp : vec p ∈ S) : vec (kill i p x) ∈ S := by
 unfold kill; dsimp only; split
 · exact hx
 · rw [vec_blend]; exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hp)
lemma unkill_mem {n} (i : Fin n) (p x : Row n) (S : Submodule ℂ (Fin n → ℂ)) (hx : vec (kill i p x) ∈ S) (hp : vec p ∈ S) (hn : val p i ≠ 0) : vec x ∈ S := by
 unfold kill at hx; dsimp only at hx; split at hx
 · exact hx
 · rw [vec_blend] at hx
   have hz : (val p i : ℂ) ≠ 0 := by exact_mod_cast hn
   exact (S.smul_mem_iff hz).mp ((S.add_mem_iff_left (S.smul_mem _ hp)).mp hx)
lemma kill_rank {n} (i : Fin n) (p : Row n) (X : List (Row n)) (hp : p ∈ X) (hn : val p i ≠ 0) : Module.finrank ℂ (space X) = Module.finrank ℂ (space (X.map (kill i p))) + 1 := by
 let S := space (X.map (kill i p))
 have hem : space X = S ⊔ ℂ ∙ vec p := by
   apply le_antisymm
   · apply space_le.mpr; intro x hx
     apply unkill_mem i p x _ _ _ hn
     · exact (show S ≤ S ⊔ ℂ ∙ vec p from le_sup_left) (mem_space (List.mem_map_of_mem hx))
     · exact (show ℂ ∙ vec p ≤ S ⊔ ℂ ∙ vec p from le_sup_right) (Submodule.mem_span_singleton_self _)
   · apply sup_le
     · apply space_le.mpr; intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
       exact kill_mem i p x _ (mem_space hx) (mem_space hp)
     · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space hp)
 have hnot : vec p ∉ S := by
   let K := LinearMap.ker (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)
   have hsub : S ≤ K := by
     apply space_le.mpr; intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
     change (val (kill i p x) i : ℂ) = 0; rw [kill_at]; simp
   intro hp'; have e := hsub hp'; change (val p i : ℂ) = 0 at e; exact hn (by exact_mod_cast e)
 rw [hem,Submodule.finrank_sup_span_singleton hnot]
def replay {n} : List (Fin n) → List (Row n) → Option ℕ
 | [], X => if X.all List.isEmpty then some 0 else none
 | i::t, X => match X.find? (fun p => val p i != 0) with
   | none => replay t X
   | some p => (replay t (X.map (kill i p))).map Nat.succ
lemma replay_sound {n} (s : List (Fin n)) (X : List (Row n)) (r : ℕ) (h : replay s X = some r) : Module.finrank ℂ (space X) = r := by
 induction s generalizing X r with
 | nil =>
   simp only [replay] at h; split at h
   · rename_i he; cases h; have hz : space X = ⊥ := by
       apply le_antisymm _ bot_le; apply space_le.mpr; intro x hx; have hh := List.all_eq_true.mp he x hx; have e : x=[] := List.isEmpty_iff.mp hh; subst x; change vec (n:=n) [] = 0; ext k; simp [vec,val]
     simp [hz]
   · contradiction
 | cons i t ih =>
   simp only [replay] at h; split at h
   · exact ih _ _ h
   · rename_i p he; have hp := List.mem_of_find?_eq_some he; have hn : val p i ≠ 0 := by simpa using List.find?_some he
     cases hg : replay t (X.map (kill i p)) with
     | none => simp [hg] at h
     | some z => simp [hg] at h; subst r; exact (kill_rank i p X hp hn).trans (congrArg (· + 1) (ih _ _ hg))
def mat {n} (X : List (Row n)) : Matrix (Fin X.length) (Fin n) ℂ := fun i => vec (X.get i)
theorem matrix_rank_of_replay {n} (X : List (Row n)) (s : List (Fin n)) (r : ℕ) (h : replay s X = some r) : (mat X).rank = r := by
 have he : Set.range (mat X).transpose.col = {u | ∃ x ∈ X, vec x = u} := by
   ext z; constructor
   · rintro ⟨i,rfl⟩; exact ⟨X.get i, X.get_mem i,rfl⟩
   · rintro ⟨x,hx,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx; exact ⟨i,rfl⟩
 rw [← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols,he]; exact replay_sound s X r h
example : (mat (n:=3) [[(0,-2),(1,3)],[(0,2),(1,-3)],[(1,1),(2,2)],[]]).rank = 2 := by apply matrix_rank_of_replay _ [0,1,2]; decide +kernel
end E8So16InstantonComplex.Sparse
