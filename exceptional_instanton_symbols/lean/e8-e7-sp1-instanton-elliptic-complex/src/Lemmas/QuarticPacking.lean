import Lemmas.CubicPacking
namespace E8E7Sp1InstantonComplex.QuarticDictionary
open CubicDictionary
abbrev QP (e : Bool) := U × P e
def keep4 (d : Bool) (t : IncTuple 4) : Bool := !d || decide (t.val 0 ≠ 0)
def clip4 (d : Bool) (r : ZRow (IncTuple 4)) := r.filter (fun p => keep4 d p.1)
lemma clip4_val (d : Bool) (r : ZRow (IncTuple 4)) (t : IncTuple 4) : val (clip4 d r) t = if keep4 d t then val r t else 0 := by
  induction r with
  | nil => simp [clip4,val]
  | cons p r ih => by_cases hp : keep4 d p.1 <;> by_cases ht : keep4 d t <;> by_cases e : p.1=t <;> simp_all [clip4,val]
private lemma keep4_iff (d : Bool) (t : IncTuple 4) : keep4 d t = true ↔ notDeleted d t := by
  have ht : t.val 0 ≠ 0 ↔ ∀ j, t.val j ≠ 0 := by
    constructor
    · intro h j hj; apply h; apply le_antisymm _ (Fin.zero_le _); exact (t.2.monotone (Fin.zero_le j)).trans hj.le
    · exact fun h => h 0
  cases d <;> simp [keep4,notDeleted,ht]
def raw4 (e d : Bool) (p : QP e) := clip4 d (wedgeRow p.1 (wedgeRow p.2.1 (twoRow (RankRows.gen e p.2.2))))
lemma col4_spec (e d : Bool) (p : QP e) : (RankRows.quart e d).col p = fun t => (val (raw4 e d p) t : ℂ) := by
  classical
  let g := RankRows.gen e p.2.2
  have h2 : splitForm g = fun s => (val (twoRow g) s : ℂ) := by funext s; rw [twoRow_spec]; rfl
  funext t; change (if notDeleted d t then cwedge 3 (axis p.1) (cwedge 2 (axis p.2.1) (splitForm g)) t else 0) = _
  rw [h2,zWedge_spec,zWedge_spec,raw4,clip4_val,wedgeRow_spec]
  have he : val (wedgeRow p.2.1 (twoRow g)) = zWedge p.2.1 (val (twoRow g)) := funext (wedgeRow_spec _ _)
  dsimp only [g] at he; rw [he]; by_cases h : keep4 d t = true
  · simp [h,(keep4_iff d t).mp h,g]
  · simp [h,mt (keep4_iff d t).mpr h]
def sources4 (e : Bool) : List (QP e) := (List.ofFn (fun a : U => (sources e).map (fun p => (a,p)))).flatten
lemma sources4_cover (e : Bool) (p : QP e) : p ∈ sources4 e := by
  rcases p with ⟨a,p⟩; exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,List.mem_map.mpr ⟨p,sources_cover _ _,rfl⟩⟩
theorem ideal4_packed (e d : Bool) : idealDim e 4 d = Module.finrank ℂ (Sparse.space ((sources4 e).map (fun p => encode (raw4 e d p)))) := by
  rw [RankRows.quartic_rank,Matrix.rank_eq_finrank_span_cols]; have he := funext (col4_spec e d); rw [he]; exact compressed _ _ (sources4_cover _)
end E8E7Sp1InstantonComplex.QuarticDictionary
