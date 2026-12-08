import Lemmas.CentralRows
namespace E8So16InstantonComplex.Central
open QuarticSparse Sparse
open private mkTuple from Lemmas.QuarticSparseBridge
open private colsDrop from Lemmas.QuarticBlocks
open private qauto qauto_ok from Lemmas.QuarticAutoElim
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
def input36 (c : A) := List.ofFn (row c)
def check36 (c : A) (r : ℕ) := qauto r ((input36 c).map boxed)
noncomputable def B (c : A) : Matrix (Fin 36) KeyIx ℂ := fun j k => (val (row c j) k : ℂ)
lemma cov (c : A) (k : KeyIx) : (∀ j, val (row c j) k = 0) ∨ ∃ t : Origin, k = ix (tupleKey t.val) := by
  obtain ⟨z,rfl⟩ := ix_surj k; by_cases h : good false z
  · by_cases s : z.1=0
    · exact Or.inr ⟨⟨mkTuple false z h,s⟩,rfl⟩
    · left; intro j; rw [row,val_filter]; simp [keep,key_ix,s]
  · left; intro j; rw [row,val_filter,raw_val,val_raw,ite_eq_right h]; simp
lemma thirtytwo {ι κ : Type} [Fintype κ] (M : Matrix ι κ ℂ) : (32 • M : Matrix ι κ ℂ).rank = M.rank := by
  have e : Submodule.span ℂ (Set.range (32 • M).col) = Submodule.span ℂ (Set.range M.col) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨j,rfl⟩; have h : (32 • M).col j = (32:ℂ) • M.col j := by ext i; simp [Matrix.col,Matrix.smul_apply]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    · rintro _ ⟨j,rfl⟩; have h : M.col j = ((32:ℂ)⁻¹) • (32 • M).col j := by ext i; simp [Matrix.col,Matrix.smul_apply]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,e]
lemma rank_B (c : A) : (B c).rank = (originMatrix c).rank := by
  let r (t : Origin) := ix (tupleKey t.val)
  have he : (B c).submatrix id r = (32 • originMatrix c).transpose := by ext j t; change (val (row c j) _ : ℂ) = _; rw [val_origin]; simp [Matrix.transpose,Matrix.smul_apply]
  have hd : (B c).rank = ((B c).submatrix id r).rank := by
    apply colsDrop; intro k; rcases cov c k with h|⟨t,e⟩
    · left; funext j; change (val (row c j) k : ℂ)=0; rw [h,Int.cast_zero]
    · right; exact ⟨t,Or.inl (congrArg (B c).col e)⟩
  rw [hd,he,Matrix.rank_transpose,thirtytwo]
lemma checked (c : A) (r : ℕ) (h : check36 c r = some r) : Module.finrank ℂ (Sector c) = r := by
  rw [sector_origin_rank,← rank_B,← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]
  have hs : Submodule.span ℂ (Set.range (B c).transpose.col) = space (input36 c) := by
    unfold space; congr 1; ext z; constructor
    · rintro ⟨j,rfl⟩; exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact ⟨j,rfl⟩
  rw [hs]; have e := qauto_ok r ((input36 c).map boxed) r h
  have he : ∀ l : List (Row Size), (l.map boxed).map Cache.row = l := by intro l; induction l <;> simp_all [boxed]
  rwa [he] at e
end E8So16InstantonComplex.Central
