import Lemmas.SparseRankCheck
namespace Spin10InstantonComplex.SparseRank
variable {R : Type*} [DecidableEq R] (K : Type*) [Field K] [CharZero K]
/-- The active span is finite dimensional even when the row keys are `Nat`. -/
theorem span_finite (xs : List (Col R)) : Module.Finite K (span K xs) :=
  Module.Finite.span_of_finite K (Set.Finite.image (value K) xs.finite_toSet)

private theorem span_vanish (xs : List (Col R)) (r : R) (h : ∀ x ∈ xs, coord r x = 0)
    {v : R → K} (hv : v ∈ span K xs) : v r = 0 := by
  let P := (LinearMap.proj (R := K) (φ := fun _ : R => K) r).ker
  have hP : span K xs ≤ P := (span_le_iff K).mpr (by
    intro x hx; change (coord r x : K) = 0; rw [h x hx]; simp)
  exact hP hv

private theorem one_pivot (i : R) (p : Col R) (xs : List (Col R)) (h : coord i p ≠ 0) :
    Module.finrank K (span K (p::xs)) = Module.finrank K (span K (xs.map (clear i p))) + 1 := by
  let ys := xs.map (clear i p)
  have hz : ∀ x ∈ ys, coord i x = 0 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y,_,rfl⟩; exact coord_clear_self h _
  have hn : (value K p) ∉ span K ys := fun hv => (Rat.cast_ne_zero.mpr h : (coord i p : K) ≠ 0) (span_vanish K ys i hz hv)
  have h0 : value K p ≠ 0 := fun he => hn (he ▸ (span K ys).zero_mem)
  have hd := (Submodule.disjoint_span_singleton' h0).mpr hn
  letI : Module.Finite K (span K ys) := span_finite K _
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (span K ys) (Submodule.span K {value K p})
  rw [hd.eq_bot,finrank_span_singleton h0] at hf
  rw [span_reduction K i,span_cons]
  simpa [ys] using hf

/-- The checker does not require enumeration of the row type, only decidable key equality. -/
theorem rank_sound_keys (xs : List (Col R)) : Module.finrank K (span K xs) = rank xs := by
  suffices h : ∀ n ys, ys.length ≤ n → Module.finrank K (span K ys) = run n ys from h _ xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys hn; obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    rw [span_nil]; simp [run]
  | succ n ih =>
    intro ys hn
    cases ys with
    | nil => rw [span_nil]; simp [run]
    | cons p ys =>
      have hn' : ys.length ≤ n := by simpa using hn
      cases e : pivot? p with
      | none =>
        have hz : value K p = 0 := by ext i; simp [value,pivot_none e]
        rw [span_cons,hz,Submodule.span_zero_singleton,sup_bot_eq,ih ys hn']; simp [run,e]
      | some i =>
        rw [one_pivot K i p ys (pivot_some e),ih _ (by simpa using hn')]; simp [run,e]

/-- Bridge from sparse rows keyed by bit masks (or any other key type) to matrix
rank. Entries outside the row encoding must be zero. No Fintype on keys, no
enumeration or decidable equality on the formal row type, no column order condition. -/
theorem rank_matrix_keys {I J : Type*} [Fintype J] (A : Matrix I J ℤ) (key : I → R)
    (cs : J → Col R) (js : List J) (cover : ∀ j, j ∈ js)
    (repr : ∀ j i, coord (key i) (cs j) = (A i j : ℚ))
    (outside : ∀ j r, r ∉ Set.range key → coord r (cs j) = 0) :
    (A.map (fun z : ℤ => (z : K))).rank = rank (js.map cs) := by
  let xs := js.map cs
  let F := LinearMap.funLeft K K key
  have hxi (j : J) : F (value K (cs j)) = (A.map (fun z : ℤ => (z : K))).col j := by
    funext i; simp [F,value,repr]
  have hm : (span K xs).map F = Submodule.span K (Set.range (A.map (fun z : ℤ => (z : K))).col) := by
    rw [span,LinearMap.map_span]
    congr 1; ext v; constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨j,(hxi j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨value K (cs j),⟨cs j,List.mem_map_of_mem (cover j),rfl⟩,hxi j⟩
  have hinj : Function.Injective (F.domRestrict (span K xs)) := by
    intro a b hab
    apply Subtype.ext; funext r
    by_cases hr : r ∈ Set.range key
    · obtain ⟨i,rfl⟩ := hr; exact congrFun hab i
    · have h (x : Col R) (hx : x ∈ xs) : coord r x = 0 := by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact outside j _ hr
      exact (span_vanish K xs r h a.property).trans (span_vanish K xs r h b.property).symm
  rw [Matrix.rank_eq_finrank_span_cols,← hm,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj hinj]
  exact rank_sound_keys K xs
end Spin10InstantonComplex.SparseRank
