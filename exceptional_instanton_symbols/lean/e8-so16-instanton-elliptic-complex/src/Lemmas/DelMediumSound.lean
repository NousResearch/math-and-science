import Lemmas.DelMediumRecipe
namespace E8So16InstantonComplex.DelMedium
open Sparse QuarticSparse
private def inside (d : D) (S : Submodule ℂ (Fin Size → ℂ)) := ∀ p ∈ d, vec p.2 ∈ S
private lemma fed (d e : D) (x : List (Row Size)) (s : C) (h : feed d x s = some e) (S : Submodule ℂ (Fin Size → ℂ)) : inside e S ↔ space x ≤ S ∧ inside d S := by
  induction x generalizing s d with
  | nil => cases s <;> simp_all [feed,space_le]
  | cons x xs ih =>
    cases s with
    | nil => contradiction
    | cons p s =>
      obtain ⟨os,k⟩ := p; cases hy : reduce d x os with
      | none => simp [feed,hy] at h
      | some y =>
        cases k with
        | none =>
          cases hz : y.isEmpty with
          | false => simp only [feed,hy,Option.bind_some,hz,Bool.false_eq_true,↓reduceIte] at h; contradiction
          | true =>
            simp only [feed,hy,Option.bind_some,hz,↓reduceIte] at h
            rw [ih _ _ h]; have ey := List.isEmpty_iff.mp hz; subst y
            have ez : vec (n:=Size) [] = 0 := by ext i; simp [vec,val]
            have hx (hd : inside d S) := (reduce_mem _ _ _ _ hy S hd).mp (ez ▸ S.zero_mem)
            simp only [space_le,List.forall_mem_cons]
            exact ⟨fun ⟨ht,hd⟩ => ⟨⟨hx hd,ht⟩,hd⟩,fun ⟨⟨_,ht⟩,hd⟩ => ⟨ht,hd⟩⟩
        | some i =>
          simp only [feed,hy,Option.bind_some] at h
          rw [ih _ _ h]
          simp only [inside,List.forall_mem_cons,space_le] at *
          constructor
          · rintro ⟨ht,hv,hd⟩; exact ⟨⟨(reduce_mem _ _ _ _ hy S hd).mp hv,ht⟩,hd⟩
          · rintro ⟨⟨hv,ht⟩,hd⟩; exact ⟨ht,(reduce_mem _ _ _ _ hy S hd).mpr hv,hd⟩
private lemma absent (i : Fin Size) (x : Row Size) (h : ∀ q ∈ x, i ≠ q.1) : val x i = 0 := by
  induction x with
  | nil => rfl
  | cons q y ir => rw [val]; simp only [ite_eq_right (h q (by simp)),zero_add]; exact ir (fun q hq => h q (List.mem_cons_of_mem _ hq))
private lemma below (f : Std.TreeSet ℕ) (d : D) (h : triangular f d) (i : Fin Size) (hi : i.val ∈ f) (p) (hp : p ∈ d) : val p.2 i = 0 := by
  induction d generalizing f with
  | nil => contradiction
  | cons z d ih =>
    obtain ⟨j,x⟩ := z
    simp only [triangular,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hp with rfl|hp
    · apply absent; intro q hq e; have hh := h.1.2 q hq; rw [← e] at hh
      change f.contains i.val = true at hi; rw [hi] at hh; contradiction
    · exact ih _ h.2 (by simp [hi]) hp
private lemma tri_rank (f : Std.TreeSet ℕ) (d : D) (h : triangular f d) : Module.finrank ℂ (space (d.map Prod.snd)) = d.length := by
  induction d generalizing f with
  | nil => exact replay_sound [] [] 0 rfl
  | cons p d ih =>
    obtain ⟨i,x⟩ := p; simp only [triangular,Bool.and_eq_true,bne_iff_ne] at h
    let L := d.map Prod.snd
    have he : space (x::L) = space L ⊔ ℂ ∙ vec x := by
      apply le_antisymm
      · apply space_le.mpr; intro y hy; rcases List.mem_cons.mp hy with hy|hy
        · subst y; exact (show ℂ ∙ vec x ≤ space L ⊔ ℂ ∙ vec x from le_sup_right) (Submodule.mem_span_singleton_self _)
        · exact (show space L ≤ space L ⊔ ℂ ∙ vec x from le_sup_left) (mem_space hy)
      · apply sup_le
        · apply space_le.mpr; intro y hy; exact mem_space (List.mem_cons_of_mem _ hy)
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space List.mem_cons_self)
    have hn : vec x ∉ space L := by
      let K := LinearMap.ker (LinearMap.proj i : (Fin Size → ℂ) →ₗ[ℂ] ℂ)
      have hs : space L ≤ K := by
        apply space_le.mpr; intro r hr; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
        change (val p.2 i : ℂ) = 0; exact_mod_cast below _ _ h.2 i (by simp) p hp
      intro hx; have h0 := hs hx; change (val x i : ℂ) = 0 at h0; exact h.1.1 (by exact_mod_cast h0)
    change Module.finrank ℂ (space (x::L)) = d.length+1
    rw [he,Submodule.finrank_sup_span_singleton hn,ih _ h.2]
theorem solve_rank (d w) (x : List (Row Size)) (hx : fastInput d w = x) (s r) (h : solve x s = some r) : qRank d w = r := by
  cases hf : feed [] x s with
  | none => simp [solve,hf] at h
  | some e =>
    simp only [solve,hf,Option.bind_some] at h; split at h
    · rename_i ht; cases h
      have he (S : Submodule ℂ (Fin Size → ℂ)) : space (e.reverse.map Prod.snd) ≤ S ↔ space x ≤ S := by
        have hh := fed _ _ _ _ hf S
        simp [inside,space_le] at hh ⊢
        exact (forall_comm (α := Row Size) (β := Fin Size)).trans hh
      rw [qRank,rank_input,← fast_eq,hx,mat_rank_space,show space x = space (e.reverse.map Prod.snd) from le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl),tri_rank _ _ ht,List.length_reverse]
    · contradiction
end E8So16InstantonComplex.DelMedium
