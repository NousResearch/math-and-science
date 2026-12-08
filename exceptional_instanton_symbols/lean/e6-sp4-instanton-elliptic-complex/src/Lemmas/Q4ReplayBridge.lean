import Lemmas.Q4CertSingletons
import Lemmas.Q4FastRow
import Lemmas.Q4Buckets

namespace E6Sp4InstantonComplex.Q4Replay

set_option maxRecDepth 8192

private def weightOf (x : Q4Raw) := q4Var x.1 + q4Var x.2.1 + q4Gen x.2.2

private theorem weight_raw (p : Q4Ix) : weightOf (q4Raw p) = q4Source p := rfl

attribute [local irreducible] q4Weights q4Matrix q4Source q4Pack q4Col q4Space q4Row
  QuarticSparse.out weightOf fastRow bucket

private def color (w : Q4Weight) : Fin 64 := ⟨(q4Pack w % 64).toNat, by omega⟩

private noncomputable def piece (d : Bool) (b : Fin 64) : Submodule ℂ (CF 4) :=
  Submodule.span ℂ (q4Col d '' {p | color (q4Source p) = b})

/-- Use support of the evaluated form, not membership of individual sparse terms. -/
private theorem vanishes (d : Bool) (b : Fin 64) {v : CF 4} (hv : v ∈ piece d b)
    (t : IncTuple 4) (ht : color (q4Row t) ≠ b) : v t = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
  have hP : piece d b ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    change q4Col d p t = 0
    by_contra hn
    exact ht ((congrArg color (q4_column_profile d p t hn)).trans hp)
  exact hP hv

private theorem sup_pieces (d : Bool) (s : Finset (Fin 64)) :
    Module.finrank ℂ ↥(s.sup (piece d)) = ∑ b ∈ s, Module.finrank ℂ (piece d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sup_insert,Finset.sum_insert hb]
    have hd : Disjoint (piece d b) (s.sup (piece d)) := by
      apply Submodule.disjoint_def.mpr
      intro v hv₁ hv₂; funext t
      by_cases ht : color (q4Row t) = b
      · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
        have hs : s.sup (piece d) ≤ P := Finset.sup_le (by
          intro a ha u hu
          exact vanishes d a hu t (by rintro e; exact hb ((e.symm.trans ht) ▸ ha)))
        exact hs hv₂
      · exact vanishes d b hv₁ t ht
    have H := Submodule.finrank_sup_add_finrank_inf_eq (piece d b) (s.sup (piece d))
    rwa [hd.eq_bot,finrank_bot,Nat.add_zero,ih] at H

private theorem piece_sum (d : Bool) :
    (∑ w ∈ q4Weights, (q4Matrix d w).rank) = ∑ b, Module.finrank ℂ (piece d b) := by
  have hs : Finset.univ.sup (piece d) = q4Space d := by
    rw [q4_coord_span]; apply le_antisymm
    · apply Finset.sup_le; intro b _; exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
      apply Finset.le_sup (f:=piece d) (Finset.mem_univ (color (q4Source p)))
      exact Submodule.subset_span ⟨p,rfl,rfl⟩
  rw [←q4_matrix_total,←hs,sup_pieces]

/-- Membership, not list order or multiplicity, determines the source span. -/
private theorem piece_eval (d : Bool) (b : Fin 64) (xs : List Q4Raw)
    (hm : ∀ x, x ∈ xs ↔ x.1 < x.2.1 ∧ color (weightOf x) = b) :
    Module.finrank ℂ (piece d b) = Module.finrank ℂ (ThreeEC.space (xs.map (fastRow d))) := by
  let src (x : {x // x ∈ xs}) := q4Unraw x.val ((hm x.val).mp x.property).1
  have hs (x : {x // x ∈ xs}) : q4Raw (src x) = x.val := rfl
  have he : piece d b = Submodule.span ℂ (Set.range (fun (x : {x // x ∈ xs}) t =>
      (ThreeRow.val (QuarticSparse.out d (src x)) t : ℂ))) := by
    unfold piece; congr 1; ext v; constructor
    · rintro ⟨p,hp,rfl⟩
      have mem : q4Raw p ∈ xs := (hm _).mpr
        ⟨p.1.property (by decide : (0 : Fin 2) < 1),by rwa [weight_raw]⟩
      let x : {x // x ∈ xs} := ⟨q4Raw p,mem⟩
      have hxp : src x = p := q4_raw_injective (hs x)
      exact ⟨x,(QuarticSparse.row_eq d (src x)).trans (congrArg (q4Col d) hxp)⟩
    · rintro ⟨x,rfl⟩
      refine ⟨src x,?_,(QuarticSparse.row_eq d (src x)).symm⟩
      change color (q4Source (src x)) = b
      rw [←weight_raw,hs]
      exact ((hm _).mp x.property).2
  rw [he,ThreeRow.compressed (fun x => QuarticSparse.out d (src x)) xs.attach (List.mem_attach xs)]
  apply congrArg (fun rs : List ThreeEC.Row => Module.finrank ℂ (ThreeEC.space rs))
  calc
    _ = xs.attach.map (fun x => fastRow d x.val) :=
      List.map_congr_left (by intro x _; rw [←row_correct,hs])
    _ = _ := List.attach_map_val

/-- Soundness of replaying the 64 packed-weight rank certificates, with or without deletion. -/
theorem total_from_buckets (d : Bool) (n : Fin 64 → ℕ)
    (h : ∀ b, ThreeEC.rank? 1024 ((bucket b).map (fastRow d)) = some (n b)) :
    (∑ w ∈ q4Weights, (q4Matrix d w).rank) = ∑ b, n b := by
  rw [piece_sum]
  apply Finset.sum_congr rfl; intro b _
  apply Eq.trans (piece_eval d b (bucket b) _) (ThreeEC.table_rank (h b))
  intro x; simpa only [Fin.ext_iff, color, weightOf] using bucket_spec x b

end E6Sp4InstantonComplex.Q4Replay
