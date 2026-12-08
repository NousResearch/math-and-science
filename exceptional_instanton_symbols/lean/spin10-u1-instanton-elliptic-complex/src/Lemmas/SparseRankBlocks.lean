import Lemmas.SparseRankKeys
namespace Spin10InstantonComplex.SparseRank
variable {I B : Type*} [DecidableEq I]
/-- A column block vanishes at all rows outside its declared class. -/
def Supported (w : I → B) (b : B) (xs : List (Col I)) :=
  ∀ x ∈ xs, ∀ i, w i ≠ b → coord i x = 0

/-- Sufficient (not necessary for duplicate cancelling entries) sparse support test.
Only inspects stored row labels, never the space of possible row masks. -/
def checkSupport [DecidableEq B] (w : I → B) (b : B) (xs : List (Col I)) : Bool :=
  xs.all fun x => x.all fun t => decide (w t.1 = b)

theorem supported_of_check [DecidableEq B] (w : I → B) (b : B) (xs : List (Col I))
    (hc : checkSupport w b xs = true) : Supported w b xs := by
  intro x hx i hi
  apply coord_of_absent
  intro p hp he
  have hy := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) p hp
  exact hi (he ▸ (of_decide_eq_true hy : w p.1 = b))

private theorem span_zero_coord (K : Type*) [Field K] [CharZero K] (i : I) (xs : List (Col I))
    (h : ∀ x ∈ xs, coord i x = 0) {v : I → K} (hv : v ∈ span K xs) : v i = 0 := by
  let P := (LinearMap.proj (R := K) (φ := fun _ : I => K) i).ker
  have hP : span K xs ≤ P := (span_le_iff K).mpr (by
    intro x hx; change (coord i x : K) = 0; rw [h x hx]; simp)
  exact hP hv

private theorem span_append (K : Type*) [Field K] [CharZero K] (xs ys : List (Col I)) :
    span K (xs ++ ys) = span K xs ⊔ span K ys := by
  apply le_antisymm
  · apply (span_le_iff K).mpr
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact Submodule.mem_sup_left (mem_span K h)
    · exact Submodule.mem_sup_right (mem_span K h)
  · apply sup_le <;> apply (span_le_iff K).mpr <;> intro x hx <;> apply mem_span K <;> simp [hx]

/-- A partition by disjoint row supports allows each small block to be reduced
separately. Row classes may be empty; column and row order are irrelevant. -/
theorem rank_blocks_keys (w : I → B) (bs : List B) (cs : B → List (Col I)) (hn : bs.Nodup)
    (hs : ∀ b ∈ bs, Supported w b (cs b)) :
    rank (bs.flatMap cs) = (bs.map (fun b => rank (cs b))).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    have ih' := ih ht (fun c hc => hs c (List.mem_cons_of_mem _ hc))
    rw [List.flatMap_cons, List.map_cons,List.sum_cons,← ih']
    rw [← rank_sound_keys ℚ, ← rank_sound_keys ℚ, ← rank_sound_keys ℚ,span_append]
    have hd : Disjoint (span ℚ (cs b)) (span ℚ (bs.flatMap cs)) := by
      apply Submodule.disjoint_def.mpr
      intro v hv₁ hv₂; funext i
      by_cases he : w i = b
      · apply span_zero_coord ℚ i _ _ hv₂
        intro x hx
        obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
        exact hs c (List.mem_cons_of_mem _ hc) x hx i (by rintro h; exact hb (he ▸ h ▸ hc))
      · exact span_zero_coord ℚ i _ (fun x hx => hs b (by simp) x hx i he) hv₁
    let _ := span_finite ℚ (cs b)
    let _ := span_finite ℚ (bs.flatMap cs)
    have hc := Submodule.finrank_sup_add_finrank_inf_eq (span ℚ (cs b)) (span ℚ (bs.flatMap cs))
    rw [hd.eq_bot] at hc
    simpa using hc

theorem rank_matrix_blocked {R J : Type*} [Fintype J] (K : Type*) [Field K] [CharZero K]
    (A : Matrix R J ℤ) (key : R → I) (cs : J → Col I) (w : I → B)
    (bs : List B) (batch : B → List J) (hn : bs.Nodup) (cover : ∀ j, j ∈ bs.flatMap batch)
    (repr : ∀ j i, coord (key i) (cs j) = (A i j : ℚ))
    (outside : ∀ j r, r ∉ Set.range key → coord r (cs j) = 0)
    (hs : ∀ b ∈ bs, Supported w b ((batch b).map cs)) :
    (A.map (fun z : ℤ => (z : K))).rank = (bs.map fun b => rank ((batch b).map cs)).sum := by
  rw [rank_matrix_keys K A key cs (bs.flatMap batch) cover repr outside,List.map_flatMap]
  exact rank_blocks_keys w bs _ hn hs

theorem rank_blocks [Fintype I] (w : I → B) (bs : List B) (cs : B → List (Col I)) (hn : bs.Nodup)
    (hs : ∀ b ∈ bs, Supported w b (cs b)) :
    rank (bs.flatMap cs) = (bs.map (fun b => rank (cs b))).sum := rank_blocks_keys w bs cs hn hs
end Spin10InstantonComplex.SparseRank
