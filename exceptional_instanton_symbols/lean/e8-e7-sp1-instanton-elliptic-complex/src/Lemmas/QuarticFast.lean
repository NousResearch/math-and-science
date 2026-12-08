import Lemmas.QuarticInsertion
namespace E8E7Sp1InstantonComplex.QuarticDictionary
open CubicDictionary
private lemma wedge_cons (a : U) (p : IncTuple 3 × ℤ) (ps : ZRow (IncTuple 3)) : (wedgeRow a (p::ps)).Perm (wedgeRow a [p] ++ wedgeRow a ps) := by
  rw [←Multiset.coe_eq_coe]; simp only [wedgeRow,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,←Multiset.coe_add]; ac_rfl
private lemma step (d : Bool) (a : U) (ps : ZRow (IncTuple 3)) : (encode (clip4 d (wedgeRow a ps))).Perm (nextRow d a (encode (clip d ps))) := by
  induction ps with
  | nil => simp [wedgeRow,List.ofFn_succ,clip4,clip,encode,nextRow]
  | cons p ps ih =>
    have hp := ((wedge_cons a p ps).filter (fun (q : IncTuple 4 × ℤ) => keep4 d q.1)).map (fun q : IncTuple 4 × ℤ => (key q.1,q.2))
    apply hp.trans
    change (encode (clip4 d (wedgeRow a [p] ++ wedgeRow a ps))).Perm _
    rw [show ∀ x y : ZRow (IncTuple 4), encode (clip4 d (x++y)) = encode (clip4 d x) ++ encode (clip4 d y) by simp [encode,clip4],single4]
    have eadd (rs ss : Sparse.Row) : nextRow d a (rs++ss) = nextRow d a rs ++ nextRow d a ss := by unfold nextRow; split <;> simp
    have e3 (rs ss : ZRow (IncTuple 3)) : encode (clip d (rs++ss)) = encode (clip d rs) ++ encode (clip d ss) := by simp [encode,clip]
    rw [show encode (clip d (p::ps)) = encode (clip d [p]) ++ encode (clip d ps) from e3 [p] ps,eadd]
    exact List.Perm.append_left _ ih
lemma row4_perm (e d : Bool) (p : QP e) : (encode (raw4 e d p)).Perm (Replay.row4 d (RankRows.gen e p.2.2) p.1.val p.2.1.val) := by
  apply (step d p.1 _).trans
  have h := row3_perm d e p.2 (Replay.pairs_eq _)
  change (nextRow d p.1 (encode (raw e d p.2))).Perm (nextRow d p.1 _)
  unfold nextRow; split; exact .refl _; exact h.filterMap _
def fastRows4 (e d : Bool) := (sources4 e).map fun p => Replay.row4 d (RankRows.gen e p.2.2) p.1.val p.2.1.val
theorem ideal4_fast (e d : Bool) : idealDim e 4 d = Module.finrank ℂ (Sparse.space (fastRows4 e d)) := by
  rw [ideal4_packed]; apply congrArg (fun S : Submodule ℂ (ℕ → ℂ) => Module.finrank ℂ S)
  unfold Sparse.space; apply congrArg (Submodule.span ℂ); ext x
  have HV (p : QP e) : Sparse.vec (encode (raw4 e d p)) = Sparse.vec (Replay.row4 d (RankRows.gen e p.2.2) p.1.val p.2.1.val) := by
    funext j; exact congrArg (Int.cast : ℤ → ℂ) (((row4_perm e d p).map (fun q : ℕ × ℤ => if q.1=j then q.2 else 0)).sum_eq)
  constructor <;> rintro ⟨r,hr,rfl⟩ <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  · exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(HV p).symm⟩
  · exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,HV p⟩
end E8E7Sp1InstantonComplex.QuarticDictionary
