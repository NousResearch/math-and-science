import Lemmas.Q4ReplayBridge
namespace E6Sp4InstantonComplex.Q4Fine
set_option maxRecDepth 8192
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def weight (x : Q4Raw) : Q4Weight := q4Var x.1 + q4Var x.2.1 + q4Gen x.2.2
private theorem weight_raw (p : Q4Ix) : weight (q4Raw p) = q4Source p := rfl
attribute [local irreducible] q4Weights q4Matrix q4Source q4Pack q4Col q4Space q4Row QuarticSparse.out weight Q4Replay.fastRow
noncomputable def piece (c : Q4Weight → ι) (d : Bool) (b : ι) : Submodule ℂ (CF 4) := Submodule.span ℂ (q4Col d '' {p | c (q4Source p) = b})
private theorem vanishes (c : Q4Weight → ι) (d : Bool) (b : ι) {v : CF 4} (hv : v ∈ piece c d b) (t : IncTuple 4) (ht : c (q4Row t) ≠ b) : v t = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
  have hP : piece c d b ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    change q4Col d p t = 0
    by_contra hn
    exact ht ((congrArg c (q4_column_profile d p t hn)).trans hp)
  exact hP hv
private theorem sup_pieces (c : Q4Weight → ι) (d : Bool) (s : Finset ι) : Module.finrank ℂ ↥(s.sup (piece c d)) = ∑ b ∈ s, Module.finrank ℂ (piece c d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sup_insert,Finset.sum_insert hb]
    have hd : Disjoint (piece c d b) (s.sup (piece c d)) := by
      apply Submodule.disjoint_def.mpr
      intro v hv₁ hv₂; funext t
      by_cases ht : c (q4Row t) = b
      · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
        have hs : s.sup (piece c d) ≤ P := Finset.sup_le (by
          intro a ha u hu
          exact vanishes c d a hu t (by rintro e; exact hb ((e.symm.trans ht) ▸ ha)))
        exact hs hv₂
      · exact vanishes c d b hv₁ t ht
    have H := Submodule.finrank_sup_add_finrank_inf_eq (piece c d b) (s.sup (piece c d))
    rwa [hd.eq_bot,finrank_bot,Nat.add_zero,ih] at H
theorem piece_sum (c : Q4Weight → ι) (d : Bool) : (∑ w ∈ q4Weights, (q4Matrix d w).rank) = ∑ b, Module.finrank ℂ (piece c d b) := by
  have hs : Finset.univ.sup (piece c d) = q4Space d := by
    rw [q4_coord_span]; apply le_antisymm
    · apply Finset.sup_le; intro b _; exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
      apply Finset.le_sup (f:=piece c d) (Finset.mem_univ (c (q4Source p)))
      exact Submodule.subset_span ⟨p,rfl,rfl⟩
  rw [←q4_matrix_total,←hs,sup_pieces]
theorem piece_eval (c : Q4Weight → ι) (d : Bool) (b : ι) (xs : List Q4Raw) (hm : ∀ x, x ∈ xs ↔ x.1 < x.2.1 ∧ c (weight x) = b) : Module.finrank ℂ (piece c d b) = Module.finrank ℂ (ThreeEC.space (xs.map (Q4Replay.fastRow d))) := by
  let src (x : {x // x ∈ xs}) := q4Unraw x.val ((hm x.val).mp x.property).1
  have hs (x : {x // x ∈ xs}) : q4Raw (src x) = x.val := rfl
  have he : piece c d b = Submodule.span ℂ (Set.range (fun (x : {x // x ∈ xs}) t => (ThreeRow.val (QuarticSparse.out d (src x)) t : ℂ))) := by
    unfold piece; congr 1; ext v; constructor
    · rintro ⟨p,hp,rfl⟩
      have mem : q4Raw p ∈ xs := (hm _).mpr ⟨p.1.property (by decide : (0 : Fin 2) < 1),by rwa [weight_raw]⟩
      let x : {x // x ∈ xs} := ⟨q4Raw p,mem⟩
      have hxp : src x = p := q4_raw_injective (hs x)
      exact ⟨x,(QuarticSparse.row_eq d (src x)).trans (congrArg (q4Col d) hxp)⟩
    · rintro ⟨x,rfl⟩
      refine ⟨src x,?_,(QuarticSparse.row_eq d (src x)).symm⟩
      change c (q4Source (src x)) = b
      rw [←weight_raw,hs]
      exact ((hm _).mp x.property).2
  rw [he,ThreeRow.compressed (fun x => QuarticSparse.out d (src x)) xs.attach (List.mem_attach xs)]
  apply congrArg (fun rs : List ThreeEC.Row => Module.finrank ℂ (ThreeEC.space rs))
  calc
    _ = xs.attach.map (fun x => Q4Replay.fastRow d x.val) := List.map_congr_left (by intro x _; rw [←Q4Replay.row_correct,hs])
    _ = _ := List.attach_map_val
/-- The certifier may be ThreeEC, or any other verified implementation of shard rank. -/
theorem total_from_shards (c : Q4Weight → ι) (d : Bool) (xs : ι → List Q4Raw) (n : ι → ℕ) (hm : ∀ b x, x ∈ xs b ↔ x.1 < x.2.1 ∧ c (weight x) = b) (hr : ∀ b, Module.finrank ℂ (ThreeEC.space ((xs b).map (Q4Replay.fastRow d))) = n b) : (∑ w ∈ q4Weights, (q4Matrix d w).rank) = ∑ b, n b := by
  rw [piece_sum c]; exact Finset.sum_congr rfl fun b _ => (piece_eval c d b (xs b) (hm b)).trans (hr b)
end E6Sp4InstantonComplex.Q4Fine
